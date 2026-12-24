module

public import FiniteTopologyModernThirteenDeepSevenSameOrdinaryIntermediateAudit
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightCatalogue

/-- A proposed inverse checks injectivity at one comparison per vertex.
The edge check compares one permuted successor mask for each source row. -/
def OrdinaryRoute.checkWithInverse {n : Nat} (entry : OrdinaryRoute n) (target : Rows)
    (inverse : Vector (Fin n) n) : Bool :=
  (List.finRange n).all (fun a => inverse.get (entry.label.labels.get a) == a) &&
    (List.finRange n).all fun a =>
      (entry.row[a.val]?.getD 0 &&& (2^n - 1)) ==
        extensionMask (fun j => if h : j < n then
          strict target (entry.label.labels.get a) (entry.label.labels.get ⟨j,h⟩) else false) n

theorem OrdinaryRoute.correct_of_inverse_checked {n : Nat} [NeZero n] {entry : OrdinaryRoute n}
    {target : Rows} {inverse : Vector (Fin n) n} (checked : entry.checkWithInverse target inverse = true) :
    entry.label.correct entry.row target 0 (entry.label.labels.get 0) := by
  have tests := Bool.and_eq_true_iff.mp checked
  refine ⟨?_,rfl,?_⟩
  · intro a b equal
    have undo (c : Fin n) : inverse.get (entry.label.labels.get c) = c :=
      beq_iff_eq.mp (List.all_eq_true.mp tests.1 c (List.mem_finRange c))
    rw [← undo a,← undo b,equal]
  · intro a b
    have row := beq_iff_eq.mp (List.all_eq_true.mp tests.2 a (List.mem_finRange a))
    have bit := congrArg (fun u : Nat => u.testBit b.val) row
    simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one, testBit_extensionMask, b.isLt,
      decide_true,Bool.and_true,Bool.true_and,dite_eq_left, Fin.eta, strict] using bit

theorem modelIndexLeft {xs ys : List Rows} {i n : Nat} (size : xs.length = n) (inside : i < n) :
    (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left (size.symm ▸ inside)

theorem modelIndexRight {xs ys : List Rows} {i n : Nat} (size : xs.length = n) (outside : n ≤ i) :
    (xs ++ ys)[i]? = ys[i-n]? := by
  rw [List.getElem?_append_right (size.symm ▸ outside),size]

#print axioms modelIndexLeft
#print axioms modelIndexRight

#print axioms OrdinaryRoute.correct_of_inverse_checked

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
