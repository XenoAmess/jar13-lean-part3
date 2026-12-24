module

public import FiniteTopologyModernSevenNumberedSplitMasks
public import FiniteTopologyModernSevenTightSplitBank
public import FiniteTopologyPinnedDownUp

@[expose] public section

namespace FiniteTopology

namespace MarkedOrder.TwelveDeepSevenSame

theorem NumberedSplitMasks.mem_splitPairs {P : Type*} [PartialOrder P] {x y z : P}
    {labels : Fin 10 ≃ {p : P // p ≠ y ∧ p ≠ z}} {r : Nat} {mark : Fin 10}
    (masks : NumberedSplitMasks x y z labels (seedNeighbours r mark)) :
    (masks.first,masks.second) ∈ splitPairs r mark := by
  have first : masks.first ∈ extensionSubmasks (seedNeighbours r mark) 10 := by
    apply mem_extensionSubmasks_iff.mpr
    refine ⟨masks.firstBound, subset_mask_of_bits masks.firstBound ?_⟩
    intro i hi
    rw [← masks.unionMask, Nat.testBit_or, hi, Bool.true_or]
  have second : masks.second ∈ extensionSubmasks (seedNeighbours r mark) 10 := by
    apply mem_extensionSubmasks_iff.mpr
    refine ⟨masks.secondBound, subset_mask_of_bits masks.secondBound ?_⟩
    intro i hi
    rw [← masks.unionMask, Nat.testBit_or, hi, Bool.or_true]
  have split : exactSplit (seedNeighbours r mark) masks.first masks.second = true := by
    simp only [exactSplit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨masks.unionMask,masks.shared⟩,masks.firstLarge⟩,masks.secondLarge⟩
  apply List.mem_flatMap.mpr
  refine ⟨masks.first,first,List.mem_map.mpr ⟨masks.second,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨second,split⟩

#print axioms NumberedSplitMasks.mem_splitPairs

end MarkedOrder.TwelveDeepSevenSame
end FiniteTopology