module

public import FiniteTopologyModernSevenHigherProfiles

@[expose] public section

namespace FiniteTopology

open Topology

theorem no_cover_below_cocycle_clique {P : Type*} [PartialOrder P] [Finite P] {k u : Nat}
    (tips : Fin k → P)
    (separates : ∀ i j, i ≠ j → ∃ (a b : P) (w : BinaryOneCocycle P),
      a ≤ tips i ∧ a ≤ tips j ∧ b ≤ tips i ∧ b ≤ tips j ∧
      w.weight a (tips i) - w.weight a (tips j) - w.weight b (tips i) + w.weight b (tips j) ≠ 0)
    (smaller : u < k) : ¬ HasCategoricalOpenCover (WithLowerSet P) u := by
  classical
  intro h
  obtain ⟨charts, categorical, covering⟩ := h
  let point (i : Fin k) := WithLowerSet.toLowerSet (tips i)
  let pick (i : Fin k) := Classical.choose (covering (point i))
  have includes (i : Fin k) : point i ∈ charts (pick i) := Classical.choose_spec (covering (point i))
  have separated : Function.Injective pick := by
    intro i j equal
    by_contra neq
    obtain ⟨a, b, w, ai, aj, bi, bj, nonzero⟩ := separates i j neq
    have hasI := includes i
    have hasJ : point j ∈ charts (pick i) := equal.symm ▸ includes j
    have chart := categorical (pick i)
    obtain ⟨value, exactOn⟩ := w.exact_on_categoricalOpen chart
    have lower := IsLowerSet.isOpen_iff_isLowerSet.mp chart.1
    have ma : WithLowerSet.toLowerSet a ∈ charts (pick i) := lower ai hasI
    have mb : WithLowerSet.toLowerSet b ∈ charts (pick i) := lower bi hasI
    apply nonzero
    linear_combination (exactOn ai ma hasI) - (exactOn aj ma hasJ) -
      (exactOn bi mb hasI) + (exactOn bj mb hasJ)
  have bound := Fintype.card_le_of_injective pick separated
  simp only [Fintype.card_fin] at bound
  exact (Nat.not_le_of_lt smaller) bound


#print axioms no_cover_below_cocycle_clique

namespace MarkedOrder.TwelveDeepSevenEndpoints

theorem no_cover_below_pair_cycles {n k u : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : Fin k → Fin n) (cycle : Fin k → Fin k → PairCycle n)
    (checked : (List.finRange k).all (fun i => (List.finRange k).all fun j =>
      decide (i = j) || (cycle i j).check r (tips i) (tips j)) = true)
    (smaller : u < k) : ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) u := by
  apply no_cover_below_cocycle_clique (P := CategoryOrder ord) (fun i => tips i) ?_ smaller
  intro i j neq
  let w := cycle i j
  have row := List.all_eq_true.mp checked i (List.mem_finRange i)
  have pair := List.all_eq_true.mp row j (List.mem_finRange j)
  have verify : w.check r (tips i) (tips j) = true :=
    (Bool.or_eq_true_iff.mp pair).resolve_left (by simp [neq])
  simp only [PairCycle.check, Bool.and_eq_true, decide_eq_true_eq] at verify
  obtain ⟨⟨⟨⟨⟨⟨ai, aj⟩, bi⟩, bj⟩, diag⟩, tri⟩, nonzero⟩ := verify
  let weights := fun (a b : Fin n) => strict w.weights a b
  have atDiag (a : Fin n) : weights a a = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp diag a (List.mem_finRange a)
  have additive (a b c : Fin n) (ab : strict r a b = true)
      (bc : strict r b c = true) : weights a c = (weights a b ^^ weights b c) := by
    have hAB := List.all_eq_true.mp (List.all_eq_true.mp tri a (List.mem_finRange a))
      b (List.mem_finRange b)
    simp only [ab, Bool.not_true, Bool.false_or] at hAB
    have hBC := List.all_eq_true.mp hAB c (List.mem_finRange c)
    simpa only [bc, Bool.not_true, Bool.false_or, beq_iff_eq] using hBC
  exact ⟨w.low, w.otherLow, encodedBinaryCocycle ord weights atDiag additive,
    Or.inr ai, Or.inr aj, Or.inr bi, Or.inr bj, nonzero⟩


#print axioms no_cover_below_pair_cycles

end MarkedOrder.TwelveDeepSevenEndpoints
end FiniteTopology
