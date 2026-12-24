module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Set Topology

theorem minimal_mark_outsiders_have_no_downBeat {P : Type*} [PartialOrder P] (m : P)
    (minimum : IsMin m) (irred : NoSameColorBeat (fun z : P => z = m)) :
    ∀ x : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}, ¬ DownBeat x := by
  intro x
  rintro ⟨y,edge,greatest⟩
  have away (p : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}) : p.val ≠ m :=
    fun equal => p.property.1 (le_of_eq equal)
  apply (noSameColorBeat_mark_iff m).mp irred x.val y.val (away x) (away y)
  refine Or.inr ⟨edge,fun q less => ?_⟩
  have aboveMark : ¬ m ≤ q := fun up => x.property.2 (up.trans less.le)
  let outside : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z} := ⟨q,fun low => aboveMark (minimum low),aboveMark⟩
  exact greatest outside less

theorem maximal_mark_outsiders_have_no_upBeat {P : Type*} [PartialOrder P] (m : P)
    (maximum : IsMax m) (irred : NoSameColorBeat (fun z : P => z = m)) :
    ∀ x : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}, ¬ UpBeat x := by
  intro x
  rintro ⟨y,edge,least⟩
  have away (p : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}) : p.val ≠ m :=
    fun equal => p.property.1 (le_of_eq equal)
  apply (noSameColorBeat_mark_iff m).mp irred x.val y.val (away x) (away y)
  refine Or.inl ⟨edge,fun q greater => ?_⟩
  have belowMark : ¬ q ≤ m := fun low => x.property.1 (greater.le.trans low)
  let outside : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z} := ⟨q,belowMark,fun up => belowMark (maximum up)⟩
  exact least outside greater

theorem two_point_noDownBeat_is_antichain {P : Type*} [PartialOrder P] [Finite P]
    (size : Nat.card P = 2) (noDown : ∀ p : P, ¬ DownBeat p) :
    ∀ x y : P, x ≤ y → x = y := by
  obtain ⟨u,v,_,full⟩ := Nat.card_eq_two_iff.mp size
  have either (x : P) : x = u ∨ x = v := by
    have inside : x ∈ ({u,v} : Set P) := full.symm ▸ mem_univ x
    simpa only [mem_insert_iff,mem_singleton_iff] using inside
  intro x y weak
  by_contra different
  have strict := lt_of_le_of_ne weak different
  have unique (q : P) (lower : q < y) : q ≤ x := by
    rcases either q with qu | qv <;> rcases either x with xu | xv <;> rcases either y with yu | yv
    all_goals first
      | exact le_of_eq (by subst_vars; rfl)
      | exact (different (by subst_vars; rfl)).elim
      | exact ((ne_of_lt lower) (by subst_vars; rfl)).elim
  exact (noDown y ⟨x,strict,unique⟩).elim

theorem extreme_mark_two_outsiders_are_antichain {P : Type*} [PartialOrder P] [Finite P]
    (m : P) (extreme : IsMin m ∨ IsMax m) (irred : NoSameColorBeat (fun z : P => z = m))
    (two : Nat.card {z : P // ¬ z ≤ m ∧ ¬ m ≤ z} = 2) :
    ∀ x y : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}, x ≤ y → x = y := by
  rcases extreme with minimum | maximum
  · exact two_point_noDownBeat_is_antichain two (minimal_mark_outsiders_have_no_downBeat m minimum irred)
  · let O := {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}
    have dualNoDown : ∀ x : Oᵒᵈ, ¬ DownBeat x :=
      maximal_mark_outsiders_have_no_upBeat m maximum irred
    have dualSize : Nat.card Oᵒᵈ = 2 := two
    intro x y bound
    exact (two_point_noDownBeat_is_antichain dualSize dualNoDown
      (OrderDual.toDual y) (OrderDual.toDual x) bound).symm

theorem minimal_mark_two_outsiders_are_minimal {P : Type*} [PartialOrder P] [Finite P]
    (m : P) (minimum : IsMin m) (irred : NoSameColorBeat (fun z : P => z = m))
    (two : Nat.card {z : P // ¬ z ≤ m ∧ ¬ m ≤ z} = 2) :
    ∀ x : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z}, IsMin x.val := by
  intro x q before
  have aboveMark : ¬ m ≤ q := fun up => x.property.2 (up.trans before)
  let other : {z : P // ¬ z ≤ m ∧ ¬ m ≤ z} :=
    ⟨q,fun low => aboveMark (minimum low),aboveMark⟩
  have same := extreme_mark_two_outsiders_are_antichain m (Or.inl minimum) irred two
    other x before
  exact le_of_eq (congrArg Subtype.val same).symm

#print axioms minimal_mark_two_outsiders_are_minimal
#print axioms minimal_mark_outsiders_have_no_downBeat
#print axioms maximal_mark_outsiders_have_no_upBeat
#print axioms extreme_mark_two_outsiders_are_antichain

end FiniteTopology.MarkedOrder.ThirteenOneSide
