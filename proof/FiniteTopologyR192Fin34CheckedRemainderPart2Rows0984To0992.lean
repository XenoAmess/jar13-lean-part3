module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0984To0992
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0984Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0984 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0984 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0984Mark00]; decide +kernel

theorem checkedPart2Row0984Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0984 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0984 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0984Mark01]; decide +kernel

theorem checkedPart2Row0984Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0984 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0984 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0984Mark02]; decide +kernel

theorem checkedPart2Row0984Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0984 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0984 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0984Mark03]; decide +kernel

theorem checkedPart2Row0984Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0984 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0984 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0984Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0984 : indexedFinalGate seedPart2Row0984 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0984) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0984Mark00, checkedPart2Row0984Mark01, checkedPart2Row0984Mark02, checkedPart2Row0984Mark03, checkedPart2Row0984Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0984

theorem checkedPart2Row0985Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0985 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0985 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0985Mark00]; decide +kernel

theorem checkedPart2Row0985Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0985 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0985 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0985Mark01]; decide +kernel

theorem checkedPart2Row0985Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0985 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0985 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0985Mark02]; decide +kernel

theorem checkedPart2Row0985Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0985 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0985 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0985Mark03]; decide +kernel

theorem checkedPart2Row0985Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0985 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0985 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0985Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0985 : indexedFinalGate seedPart2Row0985 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0985) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0985Mark00, checkedPart2Row0985Mark01, checkedPart2Row0985Mark02, checkedPart2Row0985Mark03, checkedPart2Row0985Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0985

theorem checkedPart2Row0986Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0986 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0986 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0986Mark00]; decide +kernel

theorem checkedPart2Row0986Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0986 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0986 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0986Mark01]; decide +kernel

theorem checkedPart2Row0986Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0986 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0986 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0986Mark02]; decide +kernel

theorem checkedPart2Row0986Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0986 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0986 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0986Mark03]; decide +kernel

theorem checkedPart2Row0986Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0986 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0986 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0986Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0986 : indexedFinalGate seedPart2Row0986 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0986) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0986Mark00, checkedPart2Row0986Mark01, checkedPart2Row0986Mark02, checkedPart2Row0986Mark03, checkedPart2Row0986Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0986

theorem checkedPart2Row0987Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0987 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0987 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0987Mark00]; decide +kernel

theorem checkedPart2Row0987Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0987 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0987 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0987Mark01]; decide +kernel

theorem checkedPart2Row0987Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0987 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0987 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0987Mark02]; decide +kernel

theorem checkedPart2Row0987Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0987 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0987 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0987Mark03]; decide +kernel

theorem checkedPart2Row0987Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0987 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0987 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0987Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0987 : indexedFinalGate seedPart2Row0987 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0987) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0987Mark00, checkedPart2Row0987Mark01, checkedPart2Row0987Mark02, checkedPart2Row0987Mark03, checkedPart2Row0987Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0987

theorem checkedPart2Row0988Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0988 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0988 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0988Mark00]; decide +kernel

theorem checkedPart2Row0988Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0988 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0988 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0988Mark01]; decide +kernel

theorem checkedPart2Row0988Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0988 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0988 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0988Mark02]; decide +kernel

theorem checkedPart2Row0988Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0988 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0988 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0988Mark03]; decide +kernel

theorem checkedPart2Row0988Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0988 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0988 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0988Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0988 : indexedFinalGate seedPart2Row0988 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0988) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0988Mark00, checkedPart2Row0988Mark01, checkedPart2Row0988Mark02, checkedPart2Row0988Mark03, checkedPart2Row0988Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0988

theorem checkedPart2Row0989Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0989 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0989 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0989Mark00]; decide +kernel

theorem checkedPart2Row0989Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0989 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0989 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0989Mark01]; decide +kernel

theorem checkedPart2Row0989Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0989 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0989 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0989Mark02]; decide +kernel

theorem checkedPart2Row0989Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0989 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0989 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0989Mark03]; decide +kernel

theorem checkedPart2Row0989Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0989 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0989 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0989Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0989 : indexedFinalGate seedPart2Row0989 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0989) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0989Mark00, checkedPart2Row0989Mark01, checkedPart2Row0989Mark02, checkedPart2Row0989Mark03, checkedPart2Row0989Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0989

theorem checkedPart2Row0990Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0990 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0990 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0990Mark00]; decide +kernel

theorem checkedPart2Row0990Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0990 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0990 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0990Mark01]; decide +kernel

theorem checkedPart2Row0990Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0990 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0990 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0990Mark02]; decide +kernel

theorem checkedPart2Row0990Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0990 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0990 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0990Mark03]; decide +kernel

theorem checkedPart2Row0990Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0990 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0990 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0990Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0990 : indexedFinalGate seedPart2Row0990 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0990) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0990Mark00, checkedPart2Row0990Mark01, checkedPart2Row0990Mark02, checkedPart2Row0990Mark03, checkedPart2Row0990Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0990

theorem checkedPart2Row0991Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0991 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0991 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0991Mark00]; decide +kernel

theorem checkedPart2Row0991Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0991 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0991 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0991Mark01]; decide +kernel

theorem checkedPart2Row0991Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0991 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0991 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0991Mark02]; decide +kernel

theorem checkedPart2Row0991Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0991 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0991 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0991Mark03]; decide +kernel

theorem checkedPart2Row0991Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0991 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0991 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0991Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0991 : indexedFinalGate seedPart2Row0991 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0991) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0991Mark00, checkedPart2Row0991Mark01, checkedPart2Row0991Mark02, checkedPart2Row0991Mark03, checkedPart2Row0991Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0991

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
