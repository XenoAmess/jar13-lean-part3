module

public import FiniteTopologyRiseTightCocycle

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- Deform the central ideal while fixing every other component of the overlap.
The two sides may use distinct points of that ideal when the new tip dominates it. -/
theorem deform_central [Finite C] {a b m i j t p q : C}
    (ma : m ≤ a) (mb : m ≤ b) (ia : i ≤ a) (jb : j ≤ b) (it : i ≤ t) (jt : j ≤ t)
    (exterior : ∀ z, z ≤ a → z ≤ b → ¬ z ≤ m → IsMin z ∧ z ≤ i ∧ z ≤ j)
    (pm : p ≤ m) (pi : p ≤ i) (qm : q ≤ m) (qj : q ≤ j) (across : p ≤ j ∨ m ≤ t) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let D := {z : C // z ≤ a ∧ z ≤ b}
  have outside (z : D) (miss : ¬ z.val ≤ m) :=
    exterior z.val z.property.1 z.property.2 miss
  let move (v : C) : D →o C :=
    ⟨fun z => if z.val ≤ m then v else z.val, by
      intro r s rs
      by_cases sm : s.val ≤ m
      · have rm : r.val ≤ m := (show r.val ≤ s.val from rs).trans sm
        simp only [ite_eq_left sm,ite_eq_left rm,le_refl]
      have eq : r.val = s.val := le_antisymm rs ((outside s sm).1 rs)
      rw [show r = s from Subtype.ext eq]⟩
  have app (v : C) (z : D) : move v z = if z.val ≤ m then v else z.val := rfl
  have up (z : D) : z.val ≤ move m z := by
    rw [app]
    split
    · assumption
    exact le_rfl
  have low {r : C} (rm : r ≤ m) : move r ≤ move m := by
    intro z
    rw [app,app]
    split
    · exact rm
    exact le_rfl
  have bound {v w : C} (vw : v ≤ w) (rest : ∀ z : D, ¬ z.val ≤ m → z.val ≤ w)
      (z : D) : move v z ≤ w := by
    rw [app]
    split
    · exact vw
    exact rest z (by assumption)
  have ha := bound ma fun z _ => z.property.1
  have hb := bound mb fun z _ => z.property.2
  have left := bound pi fun z miss => (outside z miss).2.1
  rcases across with pj|mt
  · have right := bound pj fun z miss => (outside z miss).2.2
    exact isCategoricalOpen_pair_union_of_common_lower_deformation_bridge
      (move p) (move m) up (low pm) ha hb left right ia jb it jt
  have right := bound qj fun z miss => (outside z miss).2.2
  have ht := bound mt fun z miss => (outside z miss).2.1.trans it
  exact split_bridge (move p) (move m) (move q) up (low pm) (low qm) ha hb ht
    left right ia jb it jt

#print axioms deform_central
end FiniteTopology.RiseTight
