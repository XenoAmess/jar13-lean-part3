module

public import FiniteTopologyLSMarkedThirteenElevenUpperRouteBridge

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology Set ContinuousMap

theorem comparison_walk_of_contractible_order {P : Type*} [PartialOrder P]
    (contracts : ContractibleSpace (WithUpperSet P)) (a b : P) :
    Relation.ReflTransGen (fun x y : P => x < y ∨ y < x) a b := by
  letI := contracts
  letI : PartialOrder (WithUpperSet P) := ‹PartialOrder P›
  exact comparison_walk_of_preconnected (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)

private theorem point_not_isolated_of_contractible_order {P : Type*} [PartialOrder P]
    (contracts : ContractibleSpace (WithUpperSet P)) {a b : P} (different : a ≠ b) :
    ∃ y, a < y ∨ y < a := by
  by_contra isolated
  have step (z : P) (path : Relation.ReflTransGen (fun x y : P => x < y ∨ y < x) a z) : z = a := by
    induction path with
    | refl => rfl
    | tail _ hit equal => exact (isolated ⟨_,equal ▸ hit⟩).elim
  exact different (step b (comparison_walk_of_contractible_order contracts a b)).symm

theorem two_nonminimal_points_of_contractible_without_greatest
    {P : Type*} [PartialOrder P] [Nontrivial P]
    (contracts : ContractibleSpace (WithUpperSet P)) (noTop : ∀ x : P, ¬ ∀ y : P, y ≤ x) :
    ∃ a b : P, ¬ IsMin a ∧ ¬ IsMin b ∧ a ≠ b := by
  obtain ⟨p,q,distinct⟩ := exists_pair_ne P
  have someNonminimal : ∃ x : P, ¬ IsMin x := by
    obtain ⟨r,forward | backward⟩ := point_not_isolated_of_contractible_order contracts distinct
    · exact ⟨r,fun min => (not_le_of_gt forward) (min forward.le)⟩
    · exact ⟨p,fun min => (not_le_of_gt backward) (min backward.le)⟩
  obtain ⟨a,nonMin⟩ := someNonminimal
  by_contra alone
  have unique {x : P} (hm : ¬ IsMin x) : x = a :=
    Classical.byContradiction (fun diff => alone ⟨a,x,nonMin,hm,fun eq => diff eq.symm⟩)
  apply noTop a
  intro x
  by_contra missing
  have differs : x ≠ a := fun eq => missing (le_of_eq eq)
  obtain ⟨y,forward | backward⟩ := point_not_isolated_of_contractible_order contracts differs
  · have nonMinY : ¬ IsMin y := fun min => (not_le_of_gt forward) (min forward.le)
    exact missing (unique nonMinY ▸ forward.le)
  · have nonMinX : ¬ IsMin x := fun min => (not_le_of_gt backward) (min backward.le)
    exact differs (unique nonMinX)

theorem minimal_count_le_card_sub_two {P : Type*} [PartialOrder P] [Finite P] [Nontrivial P]
    (contracts : ContractibleSpace (WithUpperSet P))
    (noTop : ∀ x : P, ¬ ∀ y : P, y ≤ x) :
    Nat.card {x : P // IsMin x} ≤ Nat.card P - 2 := by
  classical
  letI : Fintype P := Fintype.ofFinite _
  obtain ⟨a,b,notA,notB,distinct⟩ :=
    two_nonminimal_points_of_contractible_without_greatest contracts noTop
  have positive : Nontrivial {x : P // ¬ IsMin x} :=
    ⟨⟨⟨a,notA⟩,⟨b,notB⟩,fun same => distinct (congrArg Subtype.val same)⟩⟩
  have count : 2 ≤ Fintype.card {x : P // ¬ IsMin x} :=
    Fintype.one_lt_card_iff_nontrivial.mpr positive
  have full := Fintype.card_subtype_compl (p := fun x : P => IsMin x)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

theorem two_nonminimal_incomparable_of_contractible_without_greatest
    {P : Type*} [PartialOrder P] {a b : P}
    (contracts : ContractibleSpace (WithUpperSet P)) (noTop : ∀ x : P, ¬ ∀ y : P, y ≤ x)
    (nonminimal : ∀ x : P, ¬ IsMin x → x = a ∨ x = b) :
    (∀ x : P, x ≤ a ∨ x ≤ b) ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ IsMax a ∧ IsMax b := by
  have allBelow (x : P) : x ≤ a ∨ x ≤ b := by
    by_contra absent
    have none := not_or.mp absent
    have different : x ≠ a := fun same => none.1 (le_of_eq same)
    have minimalX : IsMin x := by
      by_contra hasSmaller
      exact (nonminimal x hasSmaller).elim different (fun same => none.2 (le_of_eq same))
    obtain ⟨y,forward | backward⟩ := point_not_isolated_of_contractible_order contracts different
    · have nonMinY : ¬ IsMin y := fun min => (not_le_of_gt forward) (min forward.le)
      exact (nonminimal y nonMinY).elim (fun same => none.1 (same ▸ forward.le))
        (fun same => none.2 (same ▸ forward.le))
    · exact (not_le_of_gt backward) (minimalX backward.le)
  have notAB : ¬ a ≤ b := fun h => noTop b fun p => (allBelow p).elim (fun pa => pa.trans h) id
  have notBA : ¬ b ≤ a := fun h => noTop a fun p => (allBelow p).elim id (fun pb => pb.trans h)
  have maxA : IsMax a := fun x before => (allBelow x).elim id (fun after => (notAB (before.trans after)).elim)
  have maxB : IsMax b := fun x before => (allBelow x).elim (fun after => (notBA (before.trans after)).elim) id
  exact ⟨allBelow,notAB,notBA,maxA,maxB⟩

theorem two_nonminimal_share_lower_of_contractible
    {P : Type*} [PartialOrder P] {a b : P}
    (contracts : ContractibleSpace (WithUpperSet P))
    (every : ∀ x : P, x ≤ a ∨ x ≤ b) (_notAB : ¬ a ≤ b) (notBA : ¬ b ≤ a) :
    ∃ c : P, c ≤ a ∧ c ≤ b := by
  by_contra nothing
  have stable {x y : P} (step : x < y ∨ y < x) (known : x ≤ a) : y ≤ a := by
    rcases step with forward | backward
    · exact (every y).elim id (fun yb => (nothing ⟨x,known,forward.le.trans yb⟩).elim)
    · exact backward.le.trans known
  have everyStep (z : P) (path : Relation.ReflTransGen (fun x y : P => x < y ∨ y < x) a z) : z ≤ a := by
    induction path with
    | refl => exact le_rfl
    | tail _ step ih => exact stable step ih
  exact notBA (everyStep b (comparison_walk_of_contractible_order contracts a b))

#print axioms comparison_walk_of_contractible_order
#print axioms two_nonminimal_points_of_contractible_without_greatest
#print axioms minimal_count_le_card_sub_two
#print axioms two_nonminimal_incomparable_of_contractible_without_greatest
#print axioms two_nonminimal_share_lower_of_contractible

end FiniteTopology.MarkedOrder.ThirteenOneSide
