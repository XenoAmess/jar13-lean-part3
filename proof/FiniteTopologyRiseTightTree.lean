module

public import FiniteTopologyRiseTightIntersection

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- The overlap is covered by one central ideal and at most two branches.
Each branch attaches through a greatest point. Distinct branches can only
meet inside the central ideal. Branches may coincide. -/
theorem deform_tree [Finite C] {a b i j k p q : C}
    (ia : i ≤ a) (ib : i ≤ b) (ja : j ≤ a) (jb : j ≤ b) (ka : k ≤ a) (kb : k ≤ b)
    (nodes : ∀ z : C, z ≤ a → z ≤ b → z ≤ i ∨ z ≤ j ∨ z ≤ k)
    (meet : ∀ z : C, z ≤ i → z ≤ k → ¬ z ≤ j → i = k)
    (pi : p ≤ i) (pj : p ≤ j) (qk : q ≤ k) (qj : q ≤ j)
    (left : ∀ z : C, z ≤ i → z ≤ j → z ≤ p)
    (right : ∀ z : C, z ≤ k → z ≤ j → z ≤ q) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let D := {z : C // z ≤ a ∧ z ≤ b}
  have last (z : D) (miss : ¬ z.val ≤ j) (off : ¬ z.val ≤ i) : z.val ≤ k :=
    ((nodes z.val z.property.1 z.property.2).resolve_left off).resolve_left miss
  let move (u v : C) (l : ∀ z : C, z ≤ i → z ≤ j → z ≤ u)
      (r : ∀ z : C, z ≤ k → z ≤ j → z ≤ v) : D →o C :=
    ⟨fun z => if z.val ≤ j then z.val else if z.val ≤ i then u else v, by
      intro s t st
      have h : s.val ≤ t.val := st
      by_cases tj : t.val ≤ j
      · simp only [ite_eq_left tj,ite_eq_left (h.trans tj),h]
      by_cases sj : s.val ≤ j
      · simp only [ite_eq_right tj,ite_eq_left sj]
        split
        · exact l _ (h.trans (by assumption)) sj
        exact r _ (h.trans (last t tj (by assumption))) sj
      by_cases ti : t.val ≤ i
      · simp only [ite_eq_right tj,ite_eq_right sj,ite_eq_left ti,ite_eq_left (h.trans ti),le_refl]
      have si : ¬ s.val ≤ i := fun si =>
        ti ((last t tj ti).trans (meet s.val si (h.trans (last t tj ti)) sj).ge)
      simp only [ite_eq_right tj,ite_eq_right sj,ite_eq_right ti,ite_eq_right si,le_refl]⟩
  let high := move i k (fun _ l _ => l) (fun _ l _ => l)
  let low := move p q left right
  have high_app (z : D) :
      high z = if z.val ≤ j then z.val else if z.val ≤ i then i else k := rfl
  have low_app (z : D) :
      low z = if z.val ≤ j then z.val else if z.val ≤ i then p else q := rfl
  have raise (z : D) : z.val ≤ high z := by
    rw [high_app]
    split
    · exact le_rfl
    split
    · assumption
    exact last z (by assumption) (by assumption)
  have shrink : low ≤ high := by
    intro z
    rw [high_app,low_app]
    split
    · exact le_rfl
    split
    · exact pi
    exact qk
  have bound {w : C} (iw : i ≤ w) (jw : j ≤ w) (kw : k ≤ w) (z : D) : high z ≤ w := by
    rw [high_app]
    split
    · exact le_trans (by assumption : z.val ≤ j) jw
    split
    · exact iw
    exact kw
  have toJ (z : D) : low z ≤ j := by
    rw [low_app]
    split
    · assumption
    split
    · exact pj
    exact qj
  exact isCategoricalOpen_pair_union_of_common_lower_deformation_bridge
    low high raise shrink (bound ia ja ka) (bound ib jb kb) toJ toJ ja jb le_rfl le_rfl

#print axioms deform_tree
end FiniteTopology.RiseTight
