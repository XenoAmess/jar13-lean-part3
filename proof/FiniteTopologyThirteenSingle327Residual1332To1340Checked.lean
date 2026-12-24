module

public import FiniteTopologyThirteenSingle327Residual1332To1340Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1332Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1332 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1332 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1332Mark00]
  decide +kernel

theorem checkedPart2Row1332Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1332 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1332 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1332Mark01]
  decide +kernel

theorem checkedPart2Row1332Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1332 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1332 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1332Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1332 : indexedFinalGate seedPart2Row1332 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1332) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1332Mark00, checkedPart2Row1332Mark01, checkedPart2Row1332Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1332

theorem checkedPart2Row1333Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1333 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1333 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1333Mark00]
  decide +kernel

theorem checkedPart2Row1333Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1333 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1333 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1333Mark01]
  decide +kernel

theorem checkedPart2Row1333Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1333 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1333 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1333Mark02]
  decide +kernel

theorem checkedPart2Row1333Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1333 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1333 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1333Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1333 : indexedFinalGate seedPart2Row1333 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1333) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1333Mark00, checkedPart2Row1333Mark01, checkedPart2Row1333Mark02, checkedPart2Row1333Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1333

theorem checkedPart2Row1334Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1334 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1334 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1334Mark00]
  decide +kernel

theorem checkedPart2Row1334Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1334 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1334 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1334Mark01]
  decide +kernel

theorem checkedPart2Row1334Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1334 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1334 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1334Mark02]
  decide +kernel

theorem checkedPart2Row1334Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1334 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1334 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1334Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1334 : indexedFinalGate seedPart2Row1334 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1334) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1334Mark00, checkedPart2Row1334Mark01, checkedPart2Row1334Mark02, checkedPart2Row1334Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1334

theorem checkedPart2Row1335Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1335 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1335 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1335Mark00]
  decide +kernel

theorem checkedPart2Row1335Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1335 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1335 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1335Mark01]
  decide +kernel

theorem checkedPart2Row1335Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1335 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1335 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1335Mark02]
  decide +kernel

theorem checkedPart2Row1335Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1335 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1335 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1335Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1335 : indexedFinalGate seedPart2Row1335 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1335) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1335Mark00, checkedPart2Row1335Mark01, checkedPart2Row1335Mark02, checkedPart2Row1335Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1335

theorem checkedPart2Row1336Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1336 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1336 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1336Mark00]
  decide +kernel

theorem checkedPart2Row1336Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1336 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1336 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1336Mark01]
  decide +kernel

theorem checkedPart2Row1336Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1336 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1336 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1336Mark02]
  decide +kernel

theorem checkedPart2Row1336Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1336 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1336 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1336Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1336 : indexedFinalGate seedPart2Row1336 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1336) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1336Mark00, checkedPart2Row1336Mark01, checkedPart2Row1336Mark02, checkedPart2Row1336Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1336

theorem checkedPart2Row1337Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1337 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1337 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1337Mark00]
  decide +kernel

theorem checkedPart2Row1337Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1337 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1337 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1337Mark01]
  decide +kernel

theorem checkedPart2Row1337Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1337 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1337 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1337Mark02]
  decide +kernel

theorem checkedPart2Row1337Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1337 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1337 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1337Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1337 : indexedFinalGate seedPart2Row1337 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1337) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1337Mark00, checkedPart2Row1337Mark01, checkedPart2Row1337Mark02, checkedPart2Row1337Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1337

theorem checkedPart2Row1338Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1338 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1338 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1338Mark00]
  decide +kernel

theorem checkedPart2Row1338Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1338 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1338 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1338Mark01]
  decide +kernel

theorem checkedPart2Row1338Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1338 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1338 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1338Mark02]
  decide +kernel

theorem checkedPart2Row1338Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1338 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1338 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1338Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1338 : indexedFinalGate seedPart2Row1338 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1338) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1338Mark00, checkedPart2Row1338Mark01, checkedPart2Row1338Mark02, checkedPart2Row1338Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1338

theorem checkedPart2Row1339Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1339 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1339 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1339Mark00]
  decide +kernel

theorem checkedPart2Row1339Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1339 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1339 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1339Mark01]
  decide +kernel

theorem checkedPart2Row1339Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1339 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1339 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1339Mark02]
  decide +kernel

theorem checkedPart2Row1339Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1339 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1339 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1339Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1339 : indexedFinalGate seedPart2Row1339 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1339) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1339Mark00, checkedPart2Row1339Mark01, checkedPart2Row1339Mark02, checkedPart2Row1339Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1339

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
