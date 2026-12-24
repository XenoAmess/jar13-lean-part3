module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure
open private pilotLeafOfScreen scanFilteredLast_mono from FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim534PilotPreparedForUpper : Rows → RelabelLower
  | [12, 83, 163, 255] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [12, 83, 175, 243] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [12, 95, 163, 243] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [12, 99, 147, 255] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 7, 5]]⟩
  | [12, 99, 159, 243] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 7, 5]]⟩
  | [12, 111, 147, 243] => ⟨8, lowDim534PilotInitial, [[0, 1, 2, 3, 4, 6, 7, 5]]⟩
  | _ => lowDim534PilotIdentityPrepared

def lowDim534PilotAdditionalWitnessMasks : List Rows :=
  [[12, 12, 243, 243], [12, 63, 195, 243], [12, 83, 163, 255], [12, 83, 175, 243], [12, 95, 163, 243], [12, 99, 147, 255], [12, 99, 159, 243], [12, 111, 147, 243]]

def lowDim534PilotCheckAdditional (upper : Rows) : Bool :=
  (lowDim534PilotAdditionalWitnessMasks.any (fun stored => upper == stored)) ||
    (!(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
      let above := transposeRows (lowDim534PilotInitial ++ upper)
      !(noPrincipalUpper 12 above) ||
        (lowDimensionalPairPartitionCheck 2 12 above || pairMergeCheck 12 above))

private theorem pilotAdditionalWitness0 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 12, 243, 243]) [12, 12, 243, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 12, 243, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let target : Rows := [3296, 3296, 768, 768, 3072, 3072, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 12, 243, 243]) [12, 12, 243, 243] =
        some ⟨1062,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 1062 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness1 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 63, 195, 243]) [12, 63, 195, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 63, 195, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let target : Rows := [3808, 3808, 768, 768, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 63, 195, 243]) [12, 63, 195, 243] =
        some ⟨2,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 2 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness2 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 83, 163, 255]) [12, 83, 163, 255]
      (transposeRows (lowDim534PilotInitial ++ [12, 83, 163, 255])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]
  let target : Rows := [3808, 3808, 2304, 2304, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 83, 163, 255]) [12, 83, 163, 255] =
        some ⟨0,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 0 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness3 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 83, 175, 243]) [12, 83, 175, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 83, 175, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]
  let target : Rows := [3808, 3808, 1280, 1280, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 83, 175, 243]) [12, 83, 175, 243] =
        some ⟨1,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 1 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness4 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 95, 163, 243]) [12, 95, 163, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 95, 163, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]
  let target : Rows := [3808, 3808, 768, 768, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 95, 163, 243]) [12, 95, 163, 243] =
        some ⟨2,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 2 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness5 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 99, 147, 255]) [12, 99, 147, 255]
      (transposeRows (lowDim534PilotInitial ++ [12, 99, 147, 255])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]
  let target : Rows := [3808, 3808, 2304, 2304, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 99, 147, 255]) [12, 99, 147, 255] =
        some ⟨0,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 0 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness6 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 99, 159, 243]) [12, 99, 159, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 99, 159, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]
  let target : Rows := [3808, 3808, 768, 768, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 99, 159, 243]) [12, 99, 159, 243] =
        some ⟨2,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 2 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotAdditionalWitness7 :
    matchPrepared 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 111, 147, 243]) [12, 111, 147, 243]
      (transposeRows (lowDim534PilotInitial ++ [12, 111, 147, 243])) = true := by
  let labels : Array Nat := #[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]
  let target : Rows := [3808, 3808, 1280, 1280, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition :
      relabelTransition 12 lowDim534IndexedBank (lowDim534PilotPreparedForUpper [12, 111, 147, 243]) [12, 111, 147, 243] =
        some ⟨1,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 1 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

theorem lowDim534PilotAdditionalScan {count : Nat} {options : List Nat} {prior : Rows}
    (checked : scanFilteredLast lowDim534PilotCompatibility count options prior
      lowDim534PilotCheckAdditional = true) :
    scanFilteredLast lowDim534PilotCompatibility count options prior
      (fun upper => prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
        lowDim534IndexedBank (lowDim534PilotPreparedForUpper upper) lowDim534PilotInitial upper) = true := by
  refine scanFilteredLast_mono (fun upper accepted => ?_) checked
  rcases Bool.or_eq_true_iff.mp accepted with documented | screened
  · obtain ⟨stored, inArchive, equal⟩ := List.any_eq_true.mp documented
    have same : upper = stored := beq_iff_eq.mp equal
    subst upper
    simp only [lowDim534PilotAdditionalWitnessMasks, List.mem_cons, List.not_mem_nil, or_false] at inArchive
    rcases inArchive with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [prunedMixedLeaf, pilotAdditionalWitness0, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness1, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness2, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness3, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness4, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness5, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness6, Bool.true_or, Bool.or_true]
    · simp only [prunedMixedLeaf, pilotAdditionalWitness7, Bool.true_or, Bool.or_true]
  · exact pilotLeafOfScreen screened

#print axioms lowDim534PilotAdditionalScan

end FiniteTopology.HighTarget
