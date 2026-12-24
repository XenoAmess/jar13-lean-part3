module

public import FiniteTopologyR139BipartiteThreeOrderBasics
public import FiniteTopologyLSWeakDeletionUntouchedBeatCore
public import FiniteTopologySmallLSBipartiteFamily
import all FiniteTopologyR139BipartiteThreeOrderBasics
import all FiniteTopologyLSWeakDeletionUntouchedBeatCore
import all FiniteTopologyModernSharpDropProof

@[expose] public section

/-! Retract a marked survivor onto the full two-minimum bipartite order
when the deleted maximal label has a replacement. -/

namespace FiniteTopology

open Topology

private theorem cover_floor_of_bipartiteThree_lifts
    {Q : Type*} [PartialOrder Q] {a b : Nat} (enough : 2 ≤ a)
    (projection : Q →o BipartiteThreeOrder a) (i j : CategoryOrder bipartiteThreeBase) (ij : i ≠ j)
    (p q : Q) (tips : Fin a → Q)
    (hp : projection p = DiscreteMaxima.base i)
    (hq : projection q = DiscreteMaxima.base j)
    (hTips : ∀ k, projection (tips k) = DiscreteMaxima.apex k)
    (pBelow : ∀ v, p ≤ tips v) (qBelow : ∀ v, q ≤ tips v)
    (cover : HasCategoricalOpenCover (WithLowerSet Q) b) : a ≤ b := by
  classical
  let mapMin : CategoryOrder bipartiteThreeBase →o CategoryOrder bipartiteTwoBase :=
    ⟨fun k => if k = i then (0 : Fin 2) else (1 : Fin 2),
      fun k l kl => (bipartiteThreeBase_discrete k l).mp kl ▸ le_rfl⟩
  let low (u : CategoryOrder bipartiteTwoBase) := if u = (0 : Fin 2) then p else q
  letI : DecidableEq (CategoryOrder bipartiteTwoBase) := inferInstanceAs (DecidableEq (Fin 2))
  let embed : BipartiteTwoOrder a →o Q :=
    ⟨Sum.elim low tips, by
      intro x y le
      induction x using DiscreteMaxima.cases <;> induction y using DiscreteMaxima.cases
      · have same : _ = _ := (bipartiteTwoBase_discrete _ _).mp
          ((DiscreteMaxima.base_le_base _ _).mp le)
        subst_vars
        exact le_rfl
      · change low _ ≤ tips _
        simp only [low]
        split
        · exact pBelow _
        · exact qBelow _
      · exact (DiscreteMaxima.not_apex_le_base _ _ le).elim
      · have same : _ = _ := (DiscreteMaxima.apex_le_apex _ _).mp le
        subst_vars
        exact le_rfl⟩
  let retraction := (mapBipartiteMinima mapMin a).comp projection
  have fixed (v : BipartiteTwoOrder a) : retraction (embed v) = v := by
    induction v using DiscreteMaxima.cases
    · rename_i x
      change Fin 2 at x
      fin_cases x
      · change mapBipartiteMinima mapMin a (projection (low (0 : Fin 2))) =
          (DiscreteMaxima.base (0 : Fin 2) : BipartiteTwoOrder a)
        have named : low (0 : Fin 2) = p := by
          unfold low <;> first | rfl | exact if_pos rfl
        rw [named,hp]
        change DiscreteMaxima.base (if i = i then (0 : Fin 2) else 1) = _
        rw [if_pos rfl] <;> rfl
      · change mapBipartiteMinima mapMin a (projection (low (1 : Fin 2))) =
          (DiscreteMaxima.base (1 : Fin 2) : BipartiteTwoOrder a)
        have named : low (1 : Fin 2) = q := by
          exact if_neg (show (1 : Fin 2) ≠ 0 by decide)
        rw [named,hq]
        change DiscreteMaxima.base (if j = i then (0 : Fin 2) else 1) = _
        rw [if_neg ij.symm] <;> rfl
    · rename_i k
      change mapBipartiteMinima mapMin a (projection (tips k)) = DiscreteMaxima.apex k
      rw [hTips]
      rfl
  have coverTwo := cover_of_order_retract embed retraction fixed cover
  exact Nat.le_of_not_gt (fun bad => (bipartiteTwoOrder_categoryTriple a enough).2.2.2 b bad coverTwo)

private theorem eq_base_of_le {a : Nat} {v : BipartiteThreeOrder a}
    (i : CategoryOrder bipartiteThreeBase) (h : v ≤ DiscreteMaxima.base i) :
    v = DiscreteMaxima.base i := by
  induction v using DiscreteMaxima.cases
  · exact congrArg DiscreteMaxima.base ((bipartiteThreeBase_discrete _ _).mp
      ((DiscreteMaxima.base_le_base _ _).mp h))
  · exact (DiscreteMaxima.not_apex_le_base _ _ h).elim

private theorem eq_apex_of_two_min_below {a : Nat} {v : BipartiteThreeOrder a}
    (i j : CategoryOrder bipartiteThreeBase) (different : i ≠ j) (k : Fin a)
    (left : DiscreteMaxima.base i ≤ v) (right : DiscreteMaxima.base j ≤ v)
    (related : v ≤ DiscreteMaxima.apex k ∨ DiscreteMaxima.apex k ≤ v) :
    v = DiscreteMaxima.apex k := by
  induction v using DiscreteMaxima.cases
  · have first := (bipartiteThreeBase_discrete _ _).mp ((DiscreteMaxima.base_le_base _ _).mp left)
    have second := (bipartiteThreeBase_discrete _ _).mp ((DiscreteMaxima.base_le_base _ _).mp right)
    exact (different (first.trans second.symm)).elim
  · exact congrArg DiscreteMaxima.apex (related.elim
      (fun h => (DiscreteMaxima.apex_le_apex _ _).mp h)
      (fun h => ((DiscreteMaxima.apex_le_apex _ _).mp h).symm))

/-- Suppose that the deleted point is an old apex in a complete three-minimum
beat core. Two lifted minima and a comparable replacement apex give an
order retract of the survivor with the full ordinary category. -/
theorem target_ordinary_ge_of_replacement_apex_of_bipartiteThree_beat_core
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) {a b : Nat} (enough : 2 ≤ a)
    (e : BipartiteThreeOrder a ≃o t) (k : Fin a) (x : P)
    (mark : (e (DiscreteMaxima.apex k)).val = x)
    (i j : CategoryOrder bipartiteThreeBase) (different : i ≠ j)
    (p q z : P)
    (pMin : p ≤ (e (DiscreteMaxima.base i)).val)
    (qMin : q ≤ (e (DiscreteMaxima.base j)).val)
    (pz : p ≤ z) (qz : q ≤ z) (away : z ≠ x)
    (related : z ≤ x ∨ x ≤ z)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ b := by
  classical
  obtain ⟨⟨ret,fixed⟩,_⟩ := path.orderRetraction_and_lowerHomotopy
  let projection : P →o BipartiteThreeOrder a :=
    ⟨fun y => e.symm (ret ⟨y,Finset.mem_univ _⟩),fun _ _ le => e.symm.monotone (ret.monotone le)⟩
  have names (y : BipartiteThreeOrder a) : projection (e y).val = y := by
    have via : ret ⟨(e y).val,Finset.mem_univ _⟩ = e y :=
      Subtype.ext (fixed ⟨(e y).val,Finset.mem_univ _⟩ (e y).property)
    change e.symm (ret ⟨(e y).val,Finset.mem_univ _⟩) = y
    rw [via,e.symm_apply_apply]
  have markImg : projection x = DiscreteMaxima.apex k := mark ▸ names _
  have pImg : projection p = DiscreteMaxima.base i :=
    eq_base_of_le i (by
      rw [← names (DiscreteMaxima.base i)]
      exact projection.monotone pMin)
  have qImg : projection q = DiscreteMaxima.base j :=
    eq_base_of_le j (by
      rw [← names (DiscreteMaxima.base j)]
      exact projection.monotone qMin)
  have zImg : projection z = DiscreteMaxima.apex k :=
    eq_apex_of_two_min_below i j different k (pImg ▸ projection.monotone pz)
      (qImg ▸ projection.monotone qz)
      (related.imp (fun h => markImg ▸ projection.monotone h) (fun h => markImg ▸ projection.monotone h))
  let Q := {y : P // y ≠ x}
  let liftP : Q := ⟨p,fun same => by
    have tags := pImg.symm.trans ((congrArg projection same).trans markImg)
    change (Sum.inl i : CategoryOrder bipartiteThreeBase ⊕ Fin a) = Sum.inr k at tags
    cases tags⟩
  let liftQ : Q := ⟨q,fun same => by
    have tags := qImg.symm.trans ((congrArg projection same).trans markImg)
    change (Sum.inl j : CategoryOrder bipartiteThreeBase ⊕ Fin a) = Sum.inr k at tags
    cases tags⟩
  let tips (l : Fin a) : Q := if same : l = k then ⟨z,away⟩ else
    ⟨(e (DiscreteMaxima.apex l)).val,fun eq =>
      same (Sum.inr.inj (e.injective (Subtype.ext (eq.trans mark.symm))))⟩
  let restricted : Q →o BipartiteThreeOrder a :=
    ⟨fun y => projection y.val,fun _ _ le => projection.monotone le⟩
  have hi (l : Fin a) : restricted (tips l) = DiscreteMaxima.apex l := by
    by_cases same : l = k
    · subst l
      have named : tips k = ⟨z,away⟩ := by simp [tips]
      rw [named]
      exact zImg
    · simp only [tips, same, dif_neg]
      change projection (e (DiscreteMaxima.apex l)).val = DiscreteMaxima.apex l
      exact names _
  have pBelow (l : Fin a) : liftP ≤ tips l := by
    by_cases same : l = k
    · subst l
      change p ≤ (tips k).val
      simpa [tips] using pz
    · change p ≤ (tips l).val
      simp only [tips,same,dif_neg]
      exact pMin.trans (e.monotone (DiscreteMaxima.base_le_apex i l))
  have qBelow (l : Fin a) : liftQ ≤ tips l := by
    by_cases same : l = k
    · subst l
      change q ≤ (tips k).val
      simpa [tips] using qz
    · change q ≤ (tips l).val
      simp only [tips,same,dif_neg]
      exact qMin.trans (e.monotone (DiscreteMaxima.base_le_apex j l))
  exact cover_floor_of_bipartiteThree_lifts enough restricted i j different liftP liftQ tips
    pImg qImg hi pBelow qBelow after

#print axioms target_ordinary_ge_of_replacement_apex_of_bipartiteThree_beat_core

end FiniteTopology
