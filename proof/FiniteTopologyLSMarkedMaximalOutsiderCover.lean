module

public import FiniteTopologyLSMarkedMaximalOutsider
import all FiniteTopologyLSMarkedMaximalOutsider
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Set Topology ThirteenDualPath
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima
open private categorical_contractible_downset from FiniteTopologyLSMarkedMaximalOutsider

/-- A categorical cover of each end can use the lower link together with principal downsets. -/
theorem capped_lower_link_covers
    (M : MarkedOrder.{0}) [Finite M.Point] {k : Nat}
    (contract : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (cap : Fin k → {x : M.Point // x ≠ M.mark})
    (full : ∀ x : M.Point, x ≤ M.mark ∨ ∃ i, x ≤ (cap i).val) :
    HasCategoricalOpenCover (WithLowerSet M.Point) (k+1) ∧
      HasCategoricalOpenCover (WithLowerSet {x : M.Point // x ≠ M.mark}) (k+1) := by
  let D := {x : M.Point // x ≠ M.mark}
  let W : Set D := {x | x.val < M.mark}
  let linkCopy : W ≃o {x : M.Point // x < M.mark} :=
    ⟨⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,ne_of_lt x.property⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have contractCopy : ContractibleSpace (WithLowerSet W) :=
    (lowerSetHomeomorph linkCopy).contractibleSpace_iff.mpr
      ((contractible_upperSet_iff_lowerSet _).mp contract)
  let source : Fin (k+1) → Set (WithLowerSet M.Point) :=
    Fin.cases (Iic (WithLowerSet.toLowerSet M.mark))
      (fun i => Iic (WithLowerSet.toLowerSet (cap i).val))
  let target : Fin (k+1) → Set (WithLowerSet D) :=
    Fin.cases {x | x.ofLowerSet ∈ W} (fun i => Iic (WithLowerSet.toLowerSet (cap i)))
  constructor
  · refine ⟨source,?_ ,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact DiscreteMaxima.principal_lower_categorical _
      · exact DiscreteMaxima.principal_lower_categorical _
    · intro x
      rcases full x.ofLowerSet with below | ⟨i,below⟩
      · exact ⟨0,below⟩
      · exact ⟨i.succ,below⟩
  · refine ⟨target,?_ ,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact categorical_contractible_downset W (fun _ _ h w => lt_of_le_of_lt h w) contractCopy
      · exact DiscreteMaxima.principal_lower_categorical _
    · intro x
      rcases full x.ofLowerSet.val with below | ⟨i,below⟩
      · exact ⟨0,lt_of_le_of_ne below x.ofLowerSet.property⟩
      · exact ⟨i.succ,below⟩

/-- With a maximal mark, a greatest outsider would make the two ordinary endpoints both two. -/
theorem no_greatest_outsider_of_maximal_profile
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (markMax : IsMax M.mark)
    (contract : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (candidate : {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}) :
    ¬ IsGreatest (univ : Set {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}) candidate := by
  intro greatest
  apply no_profile_with_lower_link_and_coprincipal_cover M actual contract candidate.val
    (fun same => candidate.property.1 (le_of_eq same))
  intro x
  by_cases below : x ≤ M.mark
  · exact Or.inl below
  have noAbove : ¬ M.mark ≤ x := fun h => below (markMax h)
  exact Or.inr (greatest.2 (mem_univ (⟨x,below,noAbove⟩ :
    {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x})))

theorem actual_maximal_mark_two_outsiders
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j) (markMax : IsMax M.mark)
    (contract : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (two : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 2) :
    (∀ u v : {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}, u ≤ v → u = v) ∧ a ≤ 3 ∧ b ≤ 3 := by
  classical
  let Outside := {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}
  obtain ⟨u,v,_,only⟩ := Nat.card_eq_two_iff.mp two
  have either (x : Outside) : x = u ∨ x = v := by
    have inPair : x ∈ ({u,v} : Set Outside) := only.symm ▸ mem_univ x
    simpa only [mem_insert_iff,mem_singleton_iff] using inPair
  refine ⟨?_,?_⟩
  · intro x y le
    by_contra different
    apply no_greatest_outsider_of_maximal_profile M actual markMax contract y
    refine ⟨mem_univ _,?_⟩
    intro z _
    rcases either z with zu | zv <;> rcases either x with xu | xv <;> rcases either y with yu | yv
    all_goals first | exact le_of_eq (by subst_vars; rfl) | exact (by subst_vars; exact le) |
      exact (different (by subst_vars; rfl)).elim
  · let caps : Fin 2 → {x : M.Point // x ≠ M.mark} :=
      fun k => if k = 0 then ⟨u.val,fun e => u.property.1 (le_of_eq e)⟩
        else ⟨v.val,fun e => v.property.1 (le_of_eq e)⟩
    have cover (x : M.Point) : x ≤ M.mark ∨ ∃ k, x ≤ (caps k).val := by
      by_cases below : x ≤ M.mark
      · exact Or.inl below
      have noAbove : ¬ M.mark ≤ x := fun h => below (markMax h)
      rcases either ⟨x,below,noAbove⟩ with h | h
      · exact Or.inr ⟨0,le_of_eq (congrArg Subtype.val h)⟩
      · exact Or.inr ⟨1,le_of_eq (congrArg Subtype.val h)⟩
    obtain ⟨sourceCover,targetCover⟩ := capped_lower_link_covers M contract caps cover
    obtain ⟨_,_,_,before,after⟩ := actual_endpoints M actual
    exact ⟨Nat.le_of_not_gt fun excess => before.1.2 3 excess sourceCover,
      Nat.le_of_not_gt fun excess => after.1.2 3 excess targetCover⟩

#print axioms capped_lower_link_covers
#print axioms no_greatest_outsider_of_maximal_profile
#print axioms actual_maximal_mark_two_outsiders

end FiniteTopology.MarkedOrder.ThirteenOneSide