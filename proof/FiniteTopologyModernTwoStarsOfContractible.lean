module

public import FiniteTopologyModernWeakParentHeightOne
public import FiniteTopologyModernSevenHeightOneProfiles

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure

/-- Two incomparable centers in a contractible upper-set topology cover all
vertices when every strict comparison points to one of the centers. The
centers have a unique common strict predecessor. -/
theorem two_stars_of_contractible {P : Type*} [PartialOrder P] [Finite P]
    {left right : P}
    (offLeft : ¬ left ≤ right) (offRight : ¬ right ≤ left)
    (ends : ∀ a b : P, a < b → b = left ∨ b = right)
    (contractible : ContractibleSpace (WithUpperSet P)) :
    (∀ x, x ≤ left ∨ x ≤ right) ∧ (∃! x, x < left ∧ x < right) := by
  classical
  have centerMax (c : P) (which : c = left ∨ c = right) : IsMax c := by
    intro other high
    by_contra reverse
    have step : c < other := lt_of_le_not_ge high reverse
    have endpoint := ends c other step
    rcases which with rfl | rfl <;> rcases endpoint with rfl | rfl
    · exact lt_irrefl _ step
    · exact offLeft step.le
    · exact offRight step.le
    · exact lt_irrefl _ step
  have height : HeightLEOne P := fun {a b c} ab bc =>
    (centerMax b (ends a b ab)).not_lt bc
  have covers (x : P) : x ≤ left ∨ x ≤ right := by
    by_contra! outside
    have isolated (z : P) (edge : x ≤ z ∨ z ≤ x) : x = z := by
      rcases edge with up | down
      · rcases lt_or_eq_of_le up with strict | equal
        · rcases ends x z strict with rfl | rfl
          · exact (outside.1 strict.le).elim
          · exact (outside.2 strict.le).elim
        · exact equal
      · rcases lt_or_eq_of_le down with strict | equal
        · rcases ends z x strict with rfl | rfl
          · exact (outside.1 le_rfl).elim
          · exact (outside.2 le_rfl).elim
        · exact equal.symm
    exact outside.1 (contractible_isolated_eq contractible x left isolated).le
  obtain ⟨center, cl, cr⟩ : ∃ x : P, x < left ∧ x < right := by
    by_contra! missing
    have stays {a b : P} (edge : a ≤ b) : a ≤ left ↔ b ≤ left := by
      refine ⟨fun al => ?_, fun bl => edge.trans bl⟩
      rcases lt_or_eq_of_le edge with strict | eq
      · rcases ends a b strict with rfl | rfl
        · exact le_rfl
        · have smaller : a < left := lt_of_le_of_ne al (fun eq => offLeft (eq ▸ strict.le))
          exact (missing a smaller strict).elim
      · exact eq ▸ al
    have path := contractible_comparable_path contractible left right
    have fixed {z : P} (trace : Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) left z) :
        z ≤ left := by
      induction trace with
      | refl => exact le_rfl
      | tail _ edge ih =>
        rcases edge with up | down
        · exact (stays up).mp ih
        · exact (stays down).mpr ih
    exact offRight (fixed path)
  refine ⟨covers,center,⟨cl,cr⟩,fun z hz => ?_⟩
  by_contra distinct
  let D := Pᵒᵈ
  have dim : HeightLEOne D := fun {a b c} ab bc => height bc ab
  have opposite : ContractibleSpace (WithUpperSet D) :=
    (contractible_upperSet_orderDual_iff P).mpr contractible
  obtain ⟨charts,limit,full⟩ := (ordinary_category_one_of_contractible
    ((contractible_upperSet_iff_lowerSet D).mp opposite)).1
  have includes (p : WithLowerSet D) : p ∈ charts 0 := by
    obtain ⟨i,inside⟩ := full p
    exact Subsingleton.elim i (0 : Fin 1) ▸ inside
  exact MarkedOrder.TwelveDeepSevenEndpoints.separate_common_predecessors dim (limit 0)
    (show (OrderDual.toDual z : D) ≠ OrderDual.toDual center from distinct)
    (show (OrderDual.toDual left : D) ≠ OrderDual.toDual right from fun eq => offLeft (congrArg OrderDual.ofDual eq).le)
    (show (OrderDual.toDual left : D) < OrderDual.toDual z from hz.1)
    (show (OrderDual.toDual left : D) < OrderDual.toDual center from cl)
    (show (OrderDual.toDual right : D) < OrderDual.toDual z from hz.2)
    (show (OrderDual.toDual right : D) < OrderDual.toDual center from cr)
    (includes (WithLowerSet.toLowerSet (OrderDual.toDual z)))
    (includes (WithLowerSet.toLowerSet (OrderDual.toDual center)))

#print axioms two_stars_of_contractible

end FiniteTopology