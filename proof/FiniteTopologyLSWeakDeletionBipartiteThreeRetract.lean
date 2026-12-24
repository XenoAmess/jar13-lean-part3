module

public import FiniteTopologyLSWeakDeletionBipartiteThreeReplacementApex
public import FiniteTopologyLSWeakDeletionThreeAnchorsWeakLink
public import Mathlib.Data.Fin.Tuple.Basic
public import FiniteTopologySmallLSBipartiteFamily
import all FiniteTopologyR139BipartiteThreeOrderBasics
import all FiniteTopologyLSWeakDeletionUntouchedBeatCore
import all FiniteTopologyLSWeakDeletionBipartiteThreeReplacementApex
import all FiniteTopologyModernSharpDropProof

@[expose] public section

/-! A complete three-minimum retract controls the ordinary category after
a weak deletion whenever its affected maximal lower link is small. -/

namespace FiniteTopology

open Topology

private theorem floor_of_delete_minimum_of_bipartiteThree_retract
    {P : Type*} [PartialOrder P] {a b : Nat} (enough : 2 ≤ a)
    (embed : BipartiteThreeOrder a →o P) (project : P →o BipartiteThreeOrder a)
    (fixed : Function.LeftInverse project embed) (i : Fin 3) (x : P)
    (mark : embed (DiscreteMaxima.base (show CategoryOrder bipartiteThreeBase from i)) = x)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ b := by
  let up : CategoryOrder bipartiteTwoBase →o CategoryOrder bipartiteThreeBase :=
    ⟨fun j => i.succAbove j, fun j k le => (bipartiteTwoBase_discrete j k).mp le ▸ le_rfl⟩
  let down : CategoryOrder bipartiteThreeBase →o CategoryOrder bipartiteTwoBase :=
    ⟨fun j => Fin.insertNth (α := fun _ : Fin 3 => Fin 2) i (0 : Fin 2) id j,
      fun j k le => (bipartiteThreeBase_discrete j k).mp le ▸ le_rfl⟩
  let inc := mapBipartiteMinima up a
  let ret := mapBipartiteMinima down a
  have undo (z : BipartiteTwoOrder a) : ret (inc z) = z := by
    induction z using DiscreteMaxima.cases
    · rename_i j
      let index : Fin 2 := j
      have slot : Fin.insertNth (α := fun _ : Fin 3 => Fin 2) i (0 : Fin 2) id
          (i.succAbove index) = index :=
        Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Fin 2) i (0 : Fin 2) id index
      exact congrArg (fun value : Fin 2 => (DiscreteMaxima.base value : BipartiteTwoOrder a)) slot
    · rfl
  let R := {y : P // y ≠ x}
  let left : BipartiteTwoOrder a →o R :=
    ⟨fun z => ⟨embed (inc z), by
      intro equal
      have tags := fixed.injective (equal.trans mark.symm)
      induction z using DiscreteMaxima.cases
      · rename_i j
        change (Sum.inl (i.succAbove j) : Fin 3 ⊕ Fin a) = Sum.inl i at tags
        exact (Fin.succAbove_ne i j) (Sum.inl.inj tags)
      · rename_i k
        change (Sum.inr k : Fin 3 ⊕ Fin a) = Sum.inl i at tags
        cases tags⟩,
      fun _ _ le => embed.monotone (inc.monotone le)⟩
  let right : R →o BipartiteTwoOrder a :=
    ⟨fun y => ret (project y.val), fun _ _ le => ret.monotone (project.monotone le)⟩
  have inverse (z : BipartiteTwoOrder a) : right (left z) = z := by
    change ret (project (embed (inc z))) = z
    rw [fixed]
    exact undo z
  have cover := cover_of_order_retract left right inverse after
  exact Nat.le_of_not_gt (fun small => (bipartiteTwoOrder_categoryTriple a enough).2.2.2 b small cover)

private theorem floor_of_replacement_apex_of_bipartiteThree_retract
    {P : Type*} [PartialOrder P] {a b : Nat} (enough : 2 ≤ a)
    (embed : BipartiteThreeOrder a →o P) (project : P →o BipartiteThreeOrder a)
    (fixed : Function.LeftInverse project embed) (k : Fin a) (x : P)
    (mark : embed (DiscreteMaxima.apex k) = x)
    (i j : CategoryOrder bipartiteThreeBase) (different : i ≠ j) (p q z : P)
    (pMin : p ≤ embed (DiscreteMaxima.base i)) (qMin : q ≤ embed (DiscreteMaxima.base j))
    (pz : p ≤ z) (qz : q ≤ z) (away : z ≠ x) (related : z ≤ x ∨ x ≤ z)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : a ≤ b := by
  have markImg : project x = DiscreteMaxima.apex k := mark ▸ fixed _
  have pImg : project p = DiscreteMaxima.base i :=
    eq_base_of_le i (by
      rw [← fixed (DiscreteMaxima.base i)]
      exact project.monotone pMin)
  have qImg : project q = DiscreteMaxima.base j :=
    eq_base_of_le j (by
      rw [← fixed (DiscreteMaxima.base j)]
      exact project.monotone qMin)
  have zImg : project z = DiscreteMaxima.apex k :=
    eq_apex_of_two_min_below i j different k (pImg ▸ project.monotone pz)
      (qImg ▸ project.monotone qz)
      (related.imp (fun h => markImg ▸ project.monotone h) (fun h => markImg ▸ project.monotone h))
  let Q := {y : P // y ≠ x}
  let liftP : Q := ⟨p,fun same => by
    have tags := pImg.symm.trans ((congrArg project same).trans markImg)
    change (Sum.inl i : CategoryOrder bipartiteThreeBase ⊕ Fin a) = Sum.inr k at tags
    cases tags⟩
  let liftQ : Q := ⟨q,fun same => by
    have tags := qImg.symm.trans ((congrArg project same).trans markImg)
    change (Sum.inl j : CategoryOrder bipartiteThreeBase ⊕ Fin a) = Sum.inr k at tags
    cases tags⟩
  classical
  let tips (l : Fin a) : Q := if same : l = k then ⟨z,away⟩ else
    ⟨embed (DiscreteMaxima.apex l), fun equal =>
      same (Sum.inr.inj (fixed.injective (equal.trans mark.symm)))⟩
  let restricted : Q →o BipartiteThreeOrder a :=
    ⟨fun y => project y.val, fun _ _ le => project.monotone le⟩
  have hTips (l : Fin a) : restricted (tips l) = DiscreteMaxima.apex l := by
    by_cases same : l = k
    · subst l
      have named : tips k = ⟨z,away⟩ := by simp [tips]
      rw [named]
      exact zImg
    · simp only [tips, same, dif_neg]
      change project (embed (DiscreteMaxima.apex l)) = DiscreteMaxima.apex l
      exact fixed _
  have pBelow (l : Fin a) : liftP ≤ tips l := by
    by_cases same : l = k
    · subst l
      change p ≤ (tips k).val
      simpa [tips] using pz
    · change p ≤ (tips l).val
      simp only [tips,same,dif_neg]
      exact pMin.trans (embed.monotone (DiscreteMaxima.base_le_apex i l))
  have qBelow (l : Fin a) : liftQ ≤ tips l := by
    by_cases same : l = k
    · subst l
      change q ≤ (tips k).val
      simpa [tips] using qz
    · change q ≤ (tips l).val
      simp only [tips,same,dif_neg]
      exact qMin.trans (embed.monotone (DiscreteMaxima.base_le_apex j l))
  exact cover_floor_of_bipartiteThree_lifts enough restricted i j different liftP liftQ tips
    pImg qImg hTips pBelow qBelow after

/-- An order retract onto a complete three-minimum bipartite order of
ordinary category at least two survives at the same category after a weak
deletion, provided the affected maximal link contains at most six points. -/
theorem target_ordinary_ge_of_weakDeletion_of_bipartiteThree_retract
    {P : Type*} [PartialOrder P] [Finite P] {a b : Nat} (enough : 2 ≤ a)
    (embed : BipartiteThreeOrder a →o P) (project : P →o BipartiteThreeOrder a)
    (fixed : Function.LeftInverse project embed) (x : P) (weak : IsWeakPoint x)
    (smallLink : ∀ k : Fin a, embed (DiscreteMaxima.apex k) = x →
      (∀ y : P, ¬ x < y) → Nat.card {y : P // y < x} ≤ 6)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ b := by
  classical
  by_cases represented : ∃ v, embed v = x
  · obtain ⟨label,located⟩ := represented
    revert located
    induction label using DiscreteMaxima.cases with
    | hb i =>
      intro located
      exact floor_of_delete_minimum_of_bipartiteThree_retract enough embed project fixed i x located after
    | ha k =>
      intro located
      let minimal (i : Fin 3) := embed (DiscreteMaxima.base (show CategoryOrder bipartiteThreeBase from i))
      have below (i : Fin 3) : minimal i < x := by
        rw [← located]
        exact lt_of_le_of_ne (embed.monotone (DiscreteMaxima.base_le_apex _ _))
          (fun eq => by
            have tags := fixed.injective eq
            change (Sum.inl i : Fin 3 ⊕ Fin a) = Sum.inr k at tags
            cases tags)
      by_cases existsAbove : ∃ z : P, x < z
      · obtain ⟨z,zAbove⟩ := existsAbove
        exact floor_of_replacement_apex_of_bipartiteThree_retract enough embed project fixed k x located
          (0 : Fin 3) (1 : Fin 3) (show (0 : Fin 3) ≠ 1 by decide) (minimal 0) (minimal 1) z le_rfl le_rfl
          ((below 0).trans zAbove).le ((below 1).trans zAbove).le zAbove.ne.symm (Or.inr zAbove.le) after
      · let maximal : ∀ y : P, ¬ x < y := fun z edge => existsAbove ⟨z,edge⟩
        let L := {u : P // u < x}
        let base : Fin 3 ↪ L := ⟨fun i => ⟨minimal i,below i⟩, fun i j equal =>
          Sum.inl.inj (fixed.injective (congrArg (fun u : L => u.val) equal))⟩
        obtain ⟨i,j,different,p,q,z,pMin,qMin,pz,qz⟩ :=
          exists_common_upper_of_small_weak_maximal_link x weak maximal (smallLink k located maximal) base
        exact floor_of_replacement_apex_of_bipartiteThree_retract enough embed project fixed k x located
          i j different p.val q.val z.val pMin qMin pz qz z.property.ne (Or.inl z.property.le) after
  · letI : Nontrivial (CategoryOrder bipartiteThreeBase) := Fin.nontrivial_iff_two_le.mpr (by decide)
    let R := {y : P // y ≠ x}
    let inc : BipartiteThreeOrder a →o R :=
      ⟨fun v => ⟨embed v, fun eq => represented ⟨v,eq⟩⟩,fun _ _ le => embed.monotone le⟩
    let ret : R →o BipartiteThreeOrder a :=
      ⟨fun y => project y.val,fun _ _ le => project.monotone le⟩
    have ordinary : HasOrdinaryCategory (WithLowerSet (BipartiteThreeOrder a)) a :=
      DiscreteMaxima.hasOrdinaryCategory bipartiteThreeBase_core (by omega)
    have cover := cover_of_order_retract inc ret fixed after
    exact Nat.le_of_not_gt (fun small => ordinary.2 b small cover)

#print axioms target_ordinary_ge_of_weakDeletion_of_bipartiteThree_retract

end FiniteTopology
