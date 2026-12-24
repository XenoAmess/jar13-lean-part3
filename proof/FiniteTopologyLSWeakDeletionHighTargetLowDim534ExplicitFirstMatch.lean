module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim534IndexedBank
public import FiniteTopologyLSWeakDeletionCanonicalPreparedBankReplay

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

/-- The first original row has an explicit valid relabeling. -/
theorem lowDim534IndexedBankFirstMatch :
    let initial : Rows := [0, 0, 0, 0, 0, 3, 3, 3]
    let upper : Rows := [12, 51, 195, 255]
    let prepared : RelabelLower := ⟨8, initial, [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
    matchPrepared 12 lowDim534IndexedBank prepared upper (transposeRows (initial ++ upper)) = true := by
  let initial : Rows := [0, 0, 0, 0, 0, 3, 3, 3]
  let upper : Rows := [12, 51, 195, 255]
  let prepared : RelabelLower := ⟨8, initial, [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  let labels : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let row : Rows := [3808, 3808, 2304, 2304, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition : relabelTransition 12 lowDim534IndexedBank prepared upper = some ⟨0, labels⟩ := by rfl
  have location : lowDim534IndexedBank.target? 0 = some row := by rfl
  change matchPrepared 12 lowDim534IndexedBank prepared upper (transposeRows (initial ++ upper)) = true
  simp only [matchPrepared, transition, location]
  decide +kernel

#print axioms lowDim534IndexedBankFirstMatch

end FiniteTopology.HighTarget
