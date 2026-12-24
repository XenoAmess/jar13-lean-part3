module

public import FiniteTopologyLSWeakDeletionTwoMinimaMarkedRise
public import FiniteTopologyLSWeakDeletionStripTwoMinima

@[expose] public section

/-! Reduce a strict ordinary rise to a two-minimum core by removing those minima. -/
namespace FiniteTopology

open ObstructionStructure Topology

universe u

/-- Two common global minima can be removed from both ends of any strict
ordinary rise to a two-minimum core. The remaining deletion is still at the
actual marked weak point and has the same two ordinary categories. -/
theorem exists_two_point_smaller_rise_of_two_target_minima
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    [Fintype {p : P // p ≠ x}] (core : NoBeat {p : P // p ≠ x})
    (count : (minima {p : P // p ≠ x}).card = 2) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {p : P // p ≠ x}) b) (rise : a < b) :
    ∃ R : Type u, ∃ order : PartialOrder R, ∃ mark : R,
      letI := order
      Finite R ∧ Nat.card R + 2 = Nat.card P ∧ IsWeakPoint mark ∧
        HasOrdinaryCategory (WithLowerSet R) a ∧
        HasOrdinaryCategory (WithLowerSet {r : R // r ≠ mark}) b := by
  classical
  let Q := {p : P // p ≠ x}
  change (minima Q).card = 2 at count
  obtain ⟨p, hp, q, hq, distinct⟩ :=
    Finset.one_lt_card.mp (show 1 < (minima Q).card by omega)
  have pm := mem_minima.mp hp
  have qm := mem_minima.mp hq
  have px := target_minimum_lt_mark_of_ordinary_weakDeletion_rise weak core count before after rise p pm
  have qx := target_minimum_lt_mark_of_ordinary_weakDeletion_rise weak core count before after rise q qm
  have pnq : ¬ p ≤ q := fun le => distinct (le_antisymm le (qm le))
  have qnp : ¬ q ≤ p := fun le => distinct (le_antisymm (pm le) le)
  have aboveQ (z : Q) (zp : z ≠ p) (zq : z ≠ q) : p ≤ z ∧ q ≤ z := by
    have nonmin : ¬ IsMin z := by
      intro zm
      have three : 3 ≤ (minima Q).card :=
        card_three_of_mem_distinct hp hq (mem_minima.mpr zm) distinct zp.symm zq.symm
      rw [count] at three
      omega
    exact ⟨(every_minimum_below_of_two_minima core count.le pm nonmin).le,
      (every_minimum_below_of_two_minima core count.le qm nonmin).le⟩
  have aboveP (z : P) (zp : z ≠ p.val) (zq : z ≠ q.val) : p.val ≤ z ∧ q.val ≤ z := by
    by_cases zx : z = x
    · exact ⟨zx.symm ▸ px.le, zx.symm ▸ qx.le⟩
    · exact aboveQ ⟨z,zx⟩ (fun eq => zp (congrArg Subtype.val eq)) (fun eq => zq (congrArg Subtype.val eq))
  let R := {r : P // r ≠ p.val ∧ r ≠ q.val}
  let mark : R := ⟨x,px.ne.symm,qx.ne.symm⟩
  have weakR := weakPoint_of_strip_two_universal_minima
    (show ¬ p.val ≤ q.val from pnq) (show ¬ q.val ≤ p.val from qnp) aboveP mark weak
  let remainingIso : {r : R // r ≠ mark} ≃o {z : Q // z ≠ p ∧ z ≠ q} :=
    ⟨⟨fun r => ⟨⟨r.val.val,fun h => r.property (Subtype.ext h)⟩,
        fun h => r.val.property.1 (congrArg Subtype.val h),
        fun h => r.val.property.2 (congrArg Subtype.val h)⟩,
      fun z => ⟨⟨z.val.val,fun h => z.property.1 (Subtype.ext h),
        fun h => z.property.2 (Subtype.ext h)⟩,fun h => z.val.property (congrArg Subtype.val h)⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),fun _ => Subtype.ext (Subtype.ext rfl)⟩,
      fun {_ _} => Iff.rfl⟩
  have inhabit : Nonempty {r : R // r ≠ mark} := by
    rcases weakR with lower | upper
    · letI := lower
      obtain ⟨r⟩ := (inferInstance : Nonempty (WithUpperSet {z : R // z < mark}))
      exact ⟨⟨(WithUpperSet.ofUpperSet r).val,(WithUpperSet.ofUpperSet r).property.ne⟩⟩
    · letI := upper
      obtain ⟨r⟩ := (inferInstance : Nonempty (WithUpperSet {z : R // mark < z}))
      exact ⟨⟨(WithUpperSet.ofUpperSet r).val,(WithUpperSet.ofUpperSet r).property.ne.symm⟩⟩
  letI : Nonempty R := ⟨mark⟩
  letI : Nonempty {z : Q // z ≠ p ∧ z ≠ q} := inhabit.map remainingIso
  have ordinaryR := ordinary_category_of_strip_two_universal_minima
    (show ¬ p.val ≤ q.val from pnq) (show ¬ q.val ≤ p.val from qnp) aboveP before
  have ordinaryQ := ordinary_category_of_strip_two_universal_minima pnq qnp aboveQ after
  have cardEq := Nat.card_congr
    (DiscreteMaxima.orderIso_of_universal_pair (P := Pᵒᵈ) p.val q.val qnp pnq aboveP).toEquiv
  change Nat.card (R ⊕ Fin 2) = Nat.card P at cardEq
  rw [Nat.card_sum] at cardEq
  have two : Nat.card (Fin 2) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [two] at cardEq
  exact ⟨R,inferInstance,mark,inferInstance,cardEq,weakR,ordinaryR,
    ordinaryQ.of_homeomorph (lowerSetHomeomorph remainingIso)⟩

#print axioms exists_two_point_smaller_rise_of_two_target_minima

end FiniteTopology
