module

public import FiniteTopologyR192Fin34MarkedDescriptors
public import FiniteTopologyR192Fin34MarkedArithmeticBridge
public import FiniteTopologyR192OriginalBeatInsertionDescriptorsAtDominator
import all FiniteTopologyR192Fin34MarkedArithmeticBridge
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open WeakDeletionMaskedBeat

private theorem arithmeticSubmasks_eq (present n : Nat) :
    Fin34Arithmetic.submasks present n = extensionSubmasks present n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fin34Arithmetic.submasks, extensionSubmasks, ih]

private theorem arithmeticClosedForMasks_eq {n : Nat} (side : Vector Nat n) :
    Fin34Arithmetic.closedForMasks side = closedForMasks side := rfl

private theorem upperMaskAt {n : Nat} (r : Rows) (mark : Fin n) :
    (upperMasks n r).get mark = extensionAbove n r mark := by
  exact Vector.getElem_ofFn (f := fun i => extensionAbove n r i) mark.isLt

private theorem lowerMaskAt {n : Nat} (r : Rows) (mark : Fin n) :
    (lowerMasks n r).get mark = extensionBelow n r mark := by
  exact Vector.getElem_ofFn (f := fun i => extensionBelow n r i) mark.isLt

def descriptorKey (d : DownUpDescriptor) : Nat × Nat := (d.below, d.above)

theorem arithmeticDominatorPairs_eq {n : Nat} (seed : Rows) (mark : Fin n) :
    Fin34Arithmetic.dominatorPairs seed mark = (beatInsertionDescriptorsAtDominator seed mark).map descriptorKey := by
  have upper : Fin34Arithmetic.upperMasks n seed = upperMasks n seed := rfl
  simp only [Fin34Arithmetic.dominatorPairs, beatInsertionDescriptorsAtDominator, upper,
    arithmeticLowerMasks_eq, arithmeticSubmasks_eq, arithmeticClosedForMasks_eq,
    upperMaskAt, lowerMaskAt, extensionPrincipalLower, extensionPrincipalUpper,
    List.map_append, List.map_map, Function.comp_apply, descriptorKey] <;> rfl

theorem all_indexed_of_residual_pairs (seed : Rows) (mark : Fin 12)
    (computed : (Fin34Arithmetic.residualPairs seed mark).all
      (fun pair => markAcceptedIndexed seed mark ⟨pair.1, pair.2⟩) = true) :
    (beatInsertionDescriptorsAtDominator seed mark).all (markAcceptedIndexed seed mark) = true := by
  apply List.all_eq_true.mpr
  intro desc listed
  cases screened : Fin34Arithmetic.elementaryAccept 12 seed mark desc.below desc.above with
  | true => exact markAcceptedIndexed_of_elementary seed mark desc screened
  | false =>
    have inPairs : descriptorKey desc ∈ Fin34Arithmetic.dominatorPairs seed mark := by
      rw [arithmeticDominatorPairs_eq]
      exact List.mem_map.mpr ⟨desc, listed, rfl⟩
    have kept : descriptorKey desc ∈ Fin34Arithmetic.residualPairs seed mark :=
      List.mem_filter.mpr ⟨inPairs, by simpa only [descriptorKey, screened, Bool.not_false]⟩
    have hit := List.all_eq_true.mp computed (descriptorKey desc) kept
    cases desc
    exact hit

#print axioms arithmeticDominatorPairs_eq
#print axioms all_indexed_of_residual_pairs

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
