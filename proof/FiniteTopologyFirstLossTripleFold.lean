module

public import FiniteTopologyFirstLossTripleBoxes

@[expose] public section

namespace FiniteTopology.FirstLossTriples
open Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u v
variable {Y : Type u} [PartialOrder Y] {P : Type v} [PartialOrder P] {x : P}

def Suprema (R : Type u) [PartialOrder R] : Prop :=
  ∀ S : R → Prop, (∀ {y z}, y ≤ z → S z → S y) →
    ContractibleSpace (WithUpperSet {z : R // S z}) → HasSupremum S

def Interpolates (x : P) : Prop :=
  ∃ p : {z : P // z ≠ x}, (∀ z : P, z < x → z ≤ p.val) ∧
    (∀ z : P, x < z → p.val ≤ z)

/-- The supremum of the lower side gives a point between the two sides. -/
theorem below (f : {z : P // z ≠ x} ≃o Y)
    (null : ContractibleSpace (WithUpperSet {z : P // z < x}))
    (test : Suprema Y) : Interpolates x := by
  let R := {z : P // z < x}
  let S (z : Y) := (f.symm z).val < x
  have lower : ∀ {z w : Y}, z ≤ w → S w → S z :=
    fun le h => lt_of_le_of_lt (f.symm.monotone le) h
  let emb (z : R) : {q : P // q ≠ x} := ⟨z.val,z.property.ne⟩
  let e (z : R) : {q : Y // S q} :=
    ⟨f (emb z),by unfold S; rw [f.symm_apply_apply]; exact z.property⟩
  let iso : R ≃o {q : Y // S q} := {
    toFun := e
    invFun := fun w => ⟨(f.symm w.val).val,w.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change (f.symm (f (emb z))).val = z.val
      rw [f.symm_apply_apply]
    right_inv := by
      intro w
      apply Subtype.ext
      exact f.apply_symm_apply w.val
    map_rel_iff' := f.le_iff_le }
  obtain ⟨j,upper,least⟩ := test S lower ((upperSetHomeomorph iso).contractibleSpace_iff.mp null)
  refine ⟨f.symm j,?_,?_⟩
  · intro z zx
    let w : R := ⟨z,zx⟩
    have le : f (emb w) ≤ f (f.symm j) :=
      (upper _ (e w).property).trans (f.apply_symm_apply j).ge
    exact f.le_iff_le.mp le
  · intro z xz
    let w : {q : P // q ≠ x} := ⟨z,xz.ne'⟩
    have le : j ≤ f w := by
      apply least
      intro y sy
      apply f.symm.le_iff_le.mp
      rw [f.symm_apply_apply]
      change (f.symm y).val ≤ z
      exact le_trans (show (f.symm y).val ≤ x from (show (f.symm y).val < x from sy).le) xz.le
    exact f.le_iff_le.mp (show f (f.symm j) ≤ f w from (f.apply_symm_apply j).le.trans le)

theorem interpolate [Finite P] (f : {z : P // z ≠ x} ≃o Y)
    (weak : IsWeakPoint x) (low : Suprema Y) (high : Suprema Yᵒᵈ) :
    Interpolates x := by
  rcases weak with l | u
  · exact below f l low
  · have null : ContractibleSpace
        (WithUpperSet {z : Pᵒᵈ // z < OrderDual.toDual x}) := by
      change ContractibleSpace (WithLowerSet {z : P // x < z})
      exact (contractible_upperSet_iff_lowerSet _).mp u
    obtain ⟨z,down,up⟩ := below (x := OrderDual.toDual x) f.dual null high
    exact ⟨z,up,down⟩

theorem retract (h : Interpolates x) :
    ∃ r : P →o {z : P // z ≠ x}, ∀ z : {z : P // z ≠ x}, r z.val = z := by
  classical
  obtain ⟨p,down,up⟩ := h
  let r (y : P) : {z : P // z ≠ x} := if h : y = x then p else ⟨y,h⟩
  have mono : Monotone r := by
    intro a b le
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · subst b
        exact le_rfl
      · rw [show r x = p from dite_eq_left rfl,show r b = ⟨b,hb⟩ from dite_eq_right hb]
        exact up _ (lt_of_le_of_ne le (Ne.symm hb))
    · rw [show r a = ⟨a,ha⟩ from dite_eq_right ha]
      by_cases hb : b = x
      · subst b
        rw [show r x = p from dite_eq_left rfl]
        exact down _ (lt_of_le_of_ne le ha)
      · rw [show r b = ⟨b,hb⟩ from dite_eq_right hb]
        exact le
  exact ⟨⟨r,mono⟩,fun z => dite_eq_right z.property⟩

/-- A common comparable vertex contradicts the first-loss link test. -/
theorem closes [Finite P] [Finite Y] (f : {z : P // z ≠ x} ≃o Y)
    (weak : IsWeakPoint x) (low : PairTest Y) (high : PairTest Yᵒᵈ)
    (live : ∀ v : {z : P // z ≠ x}, ∃ y : {z : P // z ≠ x},
       (x ≤ y.val ∨ y.val ≤ x) ∧ ¬ (v ≤ y ∨ y ≤ v)) : False := by
  obtain ⟨v,down,up⟩ := interpolate f weak
    (fun _ lower null => supremum low lower null)
    (fun _ lower null => supremum high lower null)
  obtain ⟨y,hy,ne⟩ := live v
  exact ne (hy.imp (fun le => up _ (lt_of_le_of_ne le y.property.symm))
    (fun le => down _ (lt_of_le_of_ne le y.property)))

#print axioms below
#print axioms interpolate
#print axioms retract
#print axioms closes
end FiniteTopology.FirstLossTriples