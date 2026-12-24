module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0240To0248
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0240Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0240 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0240 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0240Mark00]; decide +kernel

theorem checkedPart2Row0240Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0240 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0240 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0240Mark01]; decide +kernel

theorem checkedPart2Row0240Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0240 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0240 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0240Mark02]; decide +kernel

theorem checkedPart2Row0240Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0240 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0240 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0240Mark03]; decide +kernel

theorem checkedPart2Row0240Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0240 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0240 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0240Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0240 : indexedFinalGate seedPart2Row0240 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0240) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0240Mark00, checkedPart2Row0240Mark01, checkedPart2Row0240Mark02, checkedPart2Row0240Mark03, checkedPart2Row0240Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0240

theorem checkedPart2Row0241Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0241 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0241 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0241Mark00]; decide +kernel

theorem checkedPart2Row0241Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0241 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0241 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0241Mark01]; decide +kernel

theorem checkedPart2Row0241Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0241 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0241 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0241Mark02]; decide +kernel

theorem checkedPart2Row0241Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0241 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0241 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0241Mark03]; decide +kernel

theorem checkedPart2Row0241Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0241 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0241 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0241Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0241 : indexedFinalGate seedPart2Row0241 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0241) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0241Mark00, checkedPart2Row0241Mark01, checkedPart2Row0241Mark02, checkedPart2Row0241Mark03, checkedPart2Row0241Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0241

theorem checkedPart2Row0242Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0242 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0242 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0242Mark00]; decide +kernel

theorem checkedPart2Row0242Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0242 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0242 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0242Mark01]; decide +kernel

theorem checkedPart2Row0242Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0242 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0242 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0242Mark02]; decide +kernel

theorem checkedPart2Row0242Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0242 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0242 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0242Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0242 : indexedFinalGate seedPart2Row0242 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0242) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0242Mark00, checkedPart2Row0242Mark01, checkedPart2Row0242Mark02, checkedPart2Row0242Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0242

theorem checkedPart2Row0243Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0243 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0243 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0243Mark00]; decide +kernel

theorem checkedPart2Row0243Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0243 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0243 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0243Mark01]; decide +kernel

theorem checkedPart2Row0243Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0243 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0243 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0243Mark02]; decide +kernel

theorem checkedPart2Row0243Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0243 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0243 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0243Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0243 : indexedFinalGate seedPart2Row0243 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0243) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0243Mark00, checkedPart2Row0243Mark01, checkedPart2Row0243Mark02, checkedPart2Row0243Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0243

theorem checkedPart2Row0244Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0244 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0244 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0244Mark00]; decide +kernel

theorem checkedPart2Row0244Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0244 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0244 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0244Mark01]; decide +kernel

theorem checkedPart2Row0244Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0244 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0244 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0244Mark02]; decide +kernel

theorem checkedPart2Row0244Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0244 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0244 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0244Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0244 : indexedFinalGate seedPart2Row0244 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0244) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0244Mark00, checkedPart2Row0244Mark01, checkedPart2Row0244Mark02, checkedPart2Row0244Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0244

theorem checkedPart2Row0245Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0245 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0245 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0245Mark00]; decide +kernel

theorem checkedPart2Row0245Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0245 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0245 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0245Mark01]; decide +kernel

theorem checkedPart2Row0245Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0245 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0245 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0245Mark02]; decide +kernel

theorem checkedPart2Row0245Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0245 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0245 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0245Mark03]; decide +kernel

theorem checkedPart2Row0245Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0245 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0245 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0245Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0245 : indexedFinalGate seedPart2Row0245 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0245) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0245Mark00, checkedPart2Row0245Mark01, checkedPart2Row0245Mark02, checkedPart2Row0245Mark03, checkedPart2Row0245Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0245

theorem checkedPart2Row0246Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0246 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0246 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0246Mark00]; decide +kernel

theorem checkedPart2Row0246Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0246 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0246 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0246Mark01]; decide +kernel

theorem checkedPart2Row0246Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0246 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0246 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0246Mark02]; decide +kernel

theorem checkedPart2Row0246Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0246 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0246 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0246Mark03]; decide +kernel

theorem checkedPart2Row0246Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0246 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0246 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0246Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0246 : indexedFinalGate seedPart2Row0246 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0246) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0246Mark00, checkedPart2Row0246Mark01, checkedPart2Row0246Mark02, checkedPart2Row0246Mark03, checkedPart2Row0246Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0246

theorem checkedPart2Row0247Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0247 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0247 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0247Mark00]; decide +kernel

theorem checkedPart2Row0247Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0247 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0247 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0247Mark01]; decide +kernel

theorem checkedPart2Row0247Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0247 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0247 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0247Mark02]; decide +kernel

theorem checkedPart2Row0247Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0247 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0247 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0247Mark03]; decide +kernel

theorem checkedPart2Row0247Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0247 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0247 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0247Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0247 : indexedFinalGate seedPart2Row0247 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0247) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0247Mark00, checkedPart2Row0247Mark01, checkedPart2Row0247Mark02, checkedPart2Row0247Mark03, checkedPart2Row0247Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0247

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
