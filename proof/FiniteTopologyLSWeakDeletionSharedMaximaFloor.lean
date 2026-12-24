module

public import FiniteTopologyLSWeakDeletionBipartiteThreeRetract
public import FiniteTopologyLSWeakDeletionSharedAmbientCore
import all FiniteTopologyR139BipartiteThreeOrderBasics

@[expose] public section

/-! The common-maximum suborder gives a symbolic threshold on all
three-padded extremal cores. -/

namespace FiniteTopology

open Topology

/-- A depth-two extremal model with all of its upper vertices shared is
the complete three-minimum bipartite order. -/
def completeExtremal_orderIso_bipartiteThree (a : Nat) :
    DepthTwoExtremalOrder a a ≃o BipartiteThreeOrder a where
  toEquiv := Equiv.refl (Fin 3 ⊕ Fin a)
  map_rel_iff' := by
    intro x y
    rcases DepthTwoExtremalOrder.cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
    all_goals rcases DepthTwoExtremalOrder.cases y with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · change (DiscreteMaxima.base i : BipartiteThreeOrder a) ≤ DiscreteMaxima.base j ↔
        (DepthTwoExtremalOrder.lower i : DepthTwoExtremalOrder a a) ≤ DepthTwoExtremalOrder.lower j
      let left : CategoryOrder bipartiteThreeBase := i
      let right : CategoryOrder bipartiteThreeBase := j
      have equalBase : (DiscreteMaxima.base left : BipartiteThreeOrder a) ≤
          DiscreteMaxima.base right ↔ i = j :=
        (DiscreteMaxima.base_le_base left right).trans
          (bipartiteThreeBase_discrete left right)
      refine equalBase.trans ?_
      constructor
      · rintro rfl
        exact le_rfl
      · intro le
        rcases eq_or_lt_of_le le with same | strict
        · exact DepthTwoExtremalOrder.lower_injective same
        · obtain ⟨_,k,_,bad,_⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp strict
          exact (DepthTwoExtremalOrder.lower_ne_upper j k bad).elim
    · change (DiscreteMaxima.base i : BipartiteThreeOrder a) ≤ DiscreteMaxima.apex j ↔
        (DepthTwoExtremalOrder.lower i : DepthTwoExtremalOrder a a) ≤ DepthTwoExtremalOrder.upper j
      exact iff_of_true (DiscreteMaxima.base_le_apex _ _)
        ((DepthTwoExtremalOrder.lower_lt_upper i j).mpr (Or.inr j.isLt)).le
    · change (DiscreteMaxima.apex i : BipartiteThreeOrder a) ≤ DiscreteMaxima.base j ↔
        (DepthTwoExtremalOrder.upper i : DepthTwoExtremalOrder a a) ≤ DepthTwoExtremalOrder.lower j
      apply iff_of_false (DiscreteMaxima.not_apex_le_base i j)
      intro le
      rcases eq_or_lt_of_le le with same | strict
      · exact DepthTwoExtremalOrder.lower_ne_upper j i same.symm
      · obtain ⟨k,_,bad,_,_⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp strict
        exact DepthTwoExtremalOrder.lower_ne_upper k i bad.symm
    · change (DiscreteMaxima.apex i : BipartiteThreeOrder a) ≤ DiscreteMaxima.apex j ↔
        (DepthTwoExtremalOrder.upper i : DepthTwoExtremalOrder a a) ≤ DepthTwoExtremalOrder.upper j
      rw [DiscreteMaxima.apex_le_apex]
      constructor
      · rintro rfl
        exact le_rfl
      · intro le
        rcases eq_or_lt_of_le le with same | strict
        · exact DepthTwoExtremalOrder.upper_injective same
        · obtain ⟨k,_,bad,_,_⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp strict
          exact (DepthTwoExtremalOrder.lower_ne_upper k i bad.symm).elim

/-- With at most three points outside a depth-two extremal beat core,
weak deletion leaves ordinary category at least the number of common maxima. -/
theorem target_ordinary_ge_sharedMaxima_of_weakDeletion_of_extremal_beat_core_add_three
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {core : Finset P}
    (path : BeatDeletionPath Finset.univ core) {a r b : Nat}
    (enough : 2 ≤ r) (fits : r ≤ a) (size : Nat.card P ≤ core.card + 3)
    (model : DepthTwoExtremalOrder a r ≃o core) (x : P) (weak : IsWeakPoint x)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    r ≤ b := by
  obtain ⟨inc,ret,same,links⟩ := exists_shared_core_split_with_small_peak_links path model
    (by omega) fits size
  let equiv := completeExtremal_orderIso_bipartiteThree r
  let toBip : DepthTwoExtremalOrder r r →o BipartiteThreeOrder r := ⟨equiv,equiv.monotone⟩
  let fromBip : BipartiteThreeOrder r →o DepthTwoExtremalOrder r r := ⟨equiv.symm,equiv.symm.monotone⟩
  apply target_ordinary_ge_of_weakDeletion_of_bipartiteThree_retract enough
    (inc.comp fromBip) (toBip.comp ret) _ x weak _ after
  · intro v
    change equiv (ret (inc (equiv.symm v))) = v
    rw [same,equiv.apply_symm_apply]
  · intro k mark _
    rw [← mark]
    exact links k

#print axioms completeExtremal_orderIso_bipartiteThree
#print axioms target_ordinary_ge_sharedMaxima_of_weakDeletion_of_extremal_beat_core_add_three

end FiniteTopology
