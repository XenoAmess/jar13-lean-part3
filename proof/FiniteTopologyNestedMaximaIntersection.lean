module

public import FiniteTopologyCommonLowerReattachment
public import FiniteTopologyLSMaximalPairCover

@[expose] public section

namespace FiniteTopology.MaximalLowerHull
open Topology ContinuousMap ObstructionStructure
universe u
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Folding all vertices outside the pair onto a needs a comparison
only for the strict predecessors of b, not all nonmaximal points. -/
theorem nested_pair {P : Type u} [PartialOrder P] {a b : P} (bMax : IsMax b)
    (nested : ∀ z, z < b → z ≤ a)
    {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U)
    (ha : WithLowerSet.toLowerSet a ∈ U) (hb : WithLowerSet.toLowerSet b ∈ U) :
    ContractibleSpace (WithLowerSet {z : P // z ≤ a ∨ z ≤ b}) := by
  classical
  let D := {z : P // z ≤ a ∨ z ≤ b}
  let i : D →o P := ⟨Subtype.val, fun _ _ h => h⟩
  let r : P →o D :=
    ⟨fun z => if h : z ≤ a ∨ z ≤ b then ⟨z,h⟩ else ⟨a,Or.inl le_rfl⟩, by
      intro z w order
      change (if h : z ≤ a ∨ z ≤ b then (⟨z,h⟩ : D) else ⟨a,Or.inl le_rfl⟩) ≤
        (if h : w ≤ a ∨ w ≤ b then (⟨w,h⟩ : D) else ⟨a,Or.inl le_rfl⟩)
      by_cases same : z = w
      · subst w
        exact le_rfl
      by_cases left : z ≤ a ∨ z ≤ b
      · have za : z ≤ a := left.elim id (fun zb =>
          nested z (lt_of_le_of_ne zb (fun eq =>
            same (le_antisymm order ((show IsMax z from eq.symm ▸ bMax) order)))))
        rw [dite_eq_left left]
        split
        · exact order
        · exact za
      have right : ¬ (w ≤ a ∨ w ≤ b) := fun h =>
        left (h.imp (le_trans order) (le_trans order))
      rw [dite_eq_right left,dite_eq_right right]⟩
  obtain ⟨isOpen,c,path⟩ := categorical
  have inside (z : WithLowerSet D) : WithLowerSet.map i z ∈ U := by
    rcases (WithLowerSet.ofLowerSet z).property with first | second
    · exact Topology.IsLowerSet.isOpen_iff_isLowerSet.mp isOpen first ha
    · exact Topology.IsLowerSet.isOpen_iff_isLowerSet.mp isOpen second hb
  let inc : C(WithLowerSet D,U) :=
    ⟨fun z => ⟨WithLowerSet.map i z,inside z⟩, (WithLowerSet.map i).continuous.subtype_mk _⟩
  let out := WithLowerSet.map r
  have fix : out.comp ((⟨Subtype.val,continuous_subtype_val⟩ : C(U,WithLowerSet P)).comp inc) =
      ContinuousMap.id (WithLowerSet D) := by
    ext z
    apply WithLowerSet.ofLowerSet.injective
    apply Subtype.ext
    change (r (WithLowerSet.ofLowerSet z).val).val = (WithLowerSet.ofLowerSet z).val
    let y := WithLowerSet.ofLowerSet z
    change (if h : y.val ≤ a ∨ y.val ≤ b then (⟨y.val,h⟩ : D) else ⟨a,Or.inl le_rfl⟩).val = y.val
    rw [dite_eq_left y.property]
  have contraction := ((Homotopic.refl inc).hcomp path).hcomp (Homotopic.refl out)
  rw [fix] at contraction
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨out c,contraction⟩

variable {P : Type u} [PartialOrder P] [Finite P] {a b : P}

theorem common_of_contractible_pair (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b)
    (pair : ContractibleSpace (WithLowerSet {z : P // z ≤ a ∨ z ≤ b})) :
    ContractibleSpace (WithLowerSet (Common a b)) := by
  let D := {z : P // z ≤ a ∨ z ≤ b}
  let p : D := ⟨a,.inl le_rfl⟩
  let q : D := ⟨b,.inr le_rfl⟩
  have pm : IsMax p := fun y le => ha (show a ≤ y.val from le)
  have qm : IsMax q := fun y le => hb (show b ≤ y.val from le)
  have pq : p ≠ q := fun h => ne (congrArg Subtype.val h)
  have ends (t : D) (ht : IsMax t) : t = p ∨ t = q :=
    t.property.imp (fun h => ht.eq_of_le (show t ≤ p from h))
      (fun h => ht.eq_of_le (show t ≤ q from h))
  have swap {r s : D} (h : ContractibleSpace (WithUpperSet (Common r s))) :
      ContractibleSpace (WithUpperSet (Common s r)) := by
    let iso : Common r s ≃o Common s r :=
      ⟨⟨fun z => ⟨z.val,z.property.symm⟩,fun z => ⟨z.val,z.property.symm⟩,
        fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
    exact (upperSetHomeomorph iso).contractibleSpace_iff.mp h
  have both : ContractibleSpace (WithUpperSet (Common p q)) := by
    obtain ⟨u,v,hu,hv,uv,c⟩ := contractible_overlap pm qm pq
      ((contractible_upperSet_iff_lowerSet _).mpr pair)
    rcases ends u hu with h | h <;> rcases ends v hv with g | g
    · exact (uv (h.trans g.symm)).elim
    · rw [h,g] at c
      exact c
    · rw [h,g] at c
      exact swap c
    · exact (uv (h.trans g.symm)).elim
  let e : Common p q ≃o Common a b :=
    ⟨⟨fun z => ⟨z.val.val,z.property.1,z.property.2⟩,
      fun z => ⟨⟨z.val,.inl z.property.1⟩,z.property.1,z.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  exact (contractible_upperSet_iff_lowerSet _).mp
    ((upperSetHomeomorph e).contractibleSpace_iff.mp both)

theorem nested_after_deletion {x : P}
    (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b) (xa : x < a) (xb : x < b)
    (nested : ∀ z, z < b → z ≤ a)
    (lower : ContractibleSpace (WithUpperSet {z : P // z < x}))
    (size : Nat.card (Common a b) ≤ 8)
    {U : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen U)
    (left : WithLowerSet.toLowerSet (⟨a,xa.ne.symm⟩ : {p : P // p ≠ x}) ∈ U)
    (right : WithLowerSet.toLowerSet (⟨b,xb.ne.symm⟩ : {p : P // p ≠ x}) ∈ U) :
    ContractibleSpace (WithLowerSet {p : P // p ≤ a ∨ p ≤ b}) := by
  let Q := {z : P // z ≠ x}
  let p : Q := ⟨a,xa.ne.symm⟩
  let q : Q := ⟨b,xb.ne.symm⟩
  have pm : IsMax p := fun y le => ha (show a ≤ y.val from le)
  have qm : IsMax q := fun y le => hb (show b ≤ y.val from le)
  have pq : p ≠ q := fun h => ne (congrArg Subtype.val h)
  have pair := nested_pair (a := p) qm (fun z h => nested z.val h) cat left right
  have common := common_of_contractible_pair pm qm pq pair
  exact contractible_pair_union_of_contractible_common_lower
    (common_restore xa xb lower size common)

#print axioms nested_pair
#print axioms common_of_contractible_pair
#print axioms nested_after_deletion
end FiniteTopology.MaximalLowerHull
