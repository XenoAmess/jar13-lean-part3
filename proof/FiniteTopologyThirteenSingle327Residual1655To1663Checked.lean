module

public import FiniteTopologyThirteenSingle327Residual1655To1663Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1655Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1655 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1655 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1655Mark00]
  decide +kernel

theorem checkedPart2Row1655Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1655 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1655 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1655Mark01]
  decide +kernel

theorem checkedPart2Row1655Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1655 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1655 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1655Mark02]
  decide +kernel

theorem checkedPart2Row1655Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1655 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1655 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1655Mark03]
  decide +kernel

theorem checkedPart2Row1655Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1655 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1655 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1655Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1655 : indexedFinalGate seedPart2Row1655 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1655) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1655Mark00, checkedPart2Row1655Mark01, checkedPart2Row1655Mark02, checkedPart2Row1655Mark03, checkedPart2Row1655Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1655

theorem checkedPart2Row1656Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1656 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1656 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1656Mark00]
  decide +kernel

theorem checkedPart2Row1656Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1656 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1656 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1656Mark01]
  decide +kernel

theorem checkedPart2Row1656Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1656 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1656 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1656Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1656 : indexedFinalGate seedPart2Row1656 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1656) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1656Mark00, checkedPart2Row1656Mark01, checkedPart2Row1656Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1656

theorem checkedPart2Row1657Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1657 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1657 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1657Mark00]
  decide +kernel

theorem checkedPart2Row1657Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1657 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1657 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1657Mark01]
  decide +kernel

theorem checkedPart2Row1657Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1657 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1657 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1657Mark02]
  decide +kernel

theorem checkedPart2Row1657Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1657 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1657 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1657Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1657 : indexedFinalGate seedPart2Row1657 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1657) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1657Mark00, checkedPart2Row1657Mark01, checkedPart2Row1657Mark02, checkedPart2Row1657Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1657

theorem checkedPart2Row1658Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1658 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1658 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1658Mark00]
  decide +kernel

theorem checkedPart2Row1658Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1658 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1658 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1658Mark01]
  decide +kernel

theorem checkedPart2Row1658Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1658 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1658 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1658Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1658 : indexedFinalGate seedPart2Row1658 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1658) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1658Mark00, checkedPart2Row1658Mark01, checkedPart2Row1658Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1658

theorem checkedPart2Row1659Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1659 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1659 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1659Mark00]
  decide +kernel

theorem checkedPart2Row1659Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1659 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1659 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1659Mark01]
  decide +kernel

theorem checkedPart2Row1659Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1659 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1659 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1659Mark02]
  decide +kernel

theorem checkedPart2Row1659Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1659 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1659 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1659Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1659 : indexedFinalGate seedPart2Row1659 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1659) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1659Mark00, checkedPart2Row1659Mark01, checkedPart2Row1659Mark02, checkedPart2Row1659Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1659

theorem checkedPart2Row1660Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1660 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1660 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1660Mark00]
  decide +kernel

theorem checkedPart2Row1660Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1660 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1660 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1660Mark01]
  decide +kernel

theorem checkedPart2Row1660Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1660 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1660 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1660Mark02]
  decide +kernel

theorem checkedPart2Row1660Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1660 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1660 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1660Mark03]
  decide +kernel

theorem checkedPart2Row1660Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1660 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1660 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1660Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1660 : indexedFinalGate seedPart2Row1660 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1660) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1660Mark00, checkedPart2Row1660Mark01, checkedPart2Row1660Mark02, checkedPart2Row1660Mark03, checkedPart2Row1660Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1660

theorem checkedPart2Row1661Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1661 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1661 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1661Mark00]
  decide +kernel

theorem checkedPart2Row1661Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1661 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1661 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1661Mark01]
  decide +kernel

theorem checkedPart2Row1661Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1661 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1661 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1661Mark02]
  decide +kernel

theorem checkedPart2Row1661Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1661 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1661 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1661Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1661 : indexedFinalGate seedPart2Row1661 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1661) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1661Mark00, checkedPart2Row1661Mark01, checkedPart2Row1661Mark02, checkedPart2Row1661Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1661

theorem checkedPart2Row1662Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1662 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1662 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1662Mark00]
  decide +kernel

theorem checkedPart2Row1662Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1662 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1662 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1662Mark01]
  decide +kernel

theorem checkedPart2Row1662Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1662 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1662 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1662Mark02]
  decide +kernel

theorem checkedPart2Row1662Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1662 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1662 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1662Mark03]
  decide +kernel

theorem checkedPart2Row1662Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1662 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1662 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1662Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1662 : indexedFinalGate seedPart2Row1662 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1662) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1662Mark00, checkedPart2Row1662Mark01, checkedPart2Row1662Mark02, checkedPart2Row1662Mark03, checkedPart2Row1662Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1662

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
