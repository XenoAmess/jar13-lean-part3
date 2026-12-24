module

public import FiniteTopologyModernThirteenDeepSevenSameNoCoverBelowPairCycles

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

open Topology

/-- A square whose only nonzero cochain value is on an edge in no chain of
three vertices. The edge condition needs one vertex scan per square. -/
structure SingleEdgeSquare (n : Nat) where
  low : Fin n
  otherLow : Fin n
  edgeLow : Fin n
  edgeHigh : Fin n

def SingleEdgeSquare.weight {n : Nat} (q : SingleEdgeSquare n) (x y : Fin n) : Bool :=
  decide (x = q.edgeLow ∧ y = q.edgeHigh)

def SingleEdgeSquare.check {n : Nat} (q : SingleEdgeSquare n) (r : Rows) (i j : Fin n) : Bool :=
  strict r q.low i && strict r q.low j && strict r q.otherLow i && strict r q.otherLow j &&
    decide (q.edgeLow ≠ q.edgeHigh) &&
    (List.finRange n).all (fun v =>
      !strict r v q.edgeLow && !strict r q.edgeHigh v &&
        !(strict r q.edgeLow v && strict r v q.edgeHigh)) &&
    decide (binaryWeight (q.weight q.low i) - binaryWeight (q.weight q.low j) -
      binaryWeight (q.weight q.otherLow i) + binaryWeight (q.weight q.otherLow j) ≠ 0)

theorem SingleEdgeSquare.sound {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (q : SingleEdgeSquare n) (i j : Fin n) (passed : q.check r i j = true) :
    ∃ (a b : CategoryOrder ord) (w : BinaryOneCocycle (CategoryOrder ord)),
      a ≤ i ∧ a ≤ j ∧ b ≤ i ∧ b ≤ j ∧
      w.weight a i - w.weight a j - w.weight b i + w.weight b j ≠ 0 := by
  simp only [SingleEdgeSquare.check,Bool.and_eq_true,decide_eq_true_eq] at passed
  obtain ⟨⟨⟨⟨⟨⟨ai,aj⟩,bi⟩,bj⟩,distinct⟩,noChain⟩,nonzero⟩ := passed
  have diag (a : Fin n) : q.weight a a = false := by
    apply decide_eq_false
    exact fun h => distinct (h.1.symm.trans h.2)
  have additive (a b c : Fin n) (ab : strict r a b = true)
      (bc : strict r b c = true) : q.weight a c = (q.weight a b ^^ q.weight b c) := by
    have firstOff : q.weight a b = false := by
      apply decide_eq_false
      intro h
      have after := (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp noChain c (List.mem_finRange c))).1).2
      rw [h.2] at bc
      simp [bc] at after
    have secondOff : q.weight b c = false := by
      apply decide_eq_false
      intro h
      have before := (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp noChain a (List.mem_finRange a))).1).1
      rw [h.1] at ab
      simp [ab] at before
    have longOff : q.weight a c = false := by
      apply decide_eq_false
      intro h
      have gap := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp noChain b (List.mem_finRange b))).2
      simp [h.1.symm,h.2.symm,ab,bc] at gap
    simp [firstOff,secondOff,longOff]
  exact ⟨q.low,q.otherLow,encodedBinaryCocycle ord q.weight diag additive,
    Or.inr ai,Or.inr aj,Or.inr bi,Or.inr bj,nonzero⟩

/-- A checked array of single-edge squares gives a lower bound on the number
of ordinary category charts. -/
theorem no_cover_below_single_edge_squares {n k u : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : Fin k → Fin n) (cycles : Fin k → Fin k → SingleEdgeSquare n)
    (checked : (List.finRange k).all (fun i => (List.finRange k).all fun j =>
      decide (i = j) || (cycles i j).check r (tips i) (tips j)) = true) (less : u < k) :
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) u := by
  apply no_cover_below_cocycle_clique (P := CategoryOrder ord) tips ?_ less
  intro i j unequal
  have row := List.all_eq_true.mp checked i (List.mem_finRange i)
  have pair := List.all_eq_true.mp row j (List.mem_finRange j)
  have passed := (Bool.or_eq_true_iff.mp pair).resolve_left (by simp [unequal])
  exact (cycles i j).sound ord (tips i) (tips j) passed

#print axioms SingleEdgeSquare.sound
#print axioms no_cover_below_single_edge_squares

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints
