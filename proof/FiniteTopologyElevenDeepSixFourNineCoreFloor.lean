module

public import FiniteTopologyElevenDeepSixFourNineCoreGeometry
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologySmallLSBipartiteFamily
import all FiniteTopologyElevenDeepSixFourNineCoreGeometry
import all FiniteTopologySmallLSBipartiteFamily

@[expose] public section

namespace FiniteTopology.MarkedOrder.T11DeepSixFour

open Topology DeepEightSeedForms

private theorem select_two_five {r : Nat} (enough : 5 ≤ r) (omitted : DepthTwoExtremalOrder 6 r) :
    ∃ lo : Fin 2 ↪ Fin 3, ∃ hi : Fin 5 ↪ Fin 6,
      (∀ i, DepthTwoExtremalOrder.lower (lo i) ≠ omitted) ∧
      (∀ j, DepthTwoExtremalOrder.upper (hi j) ≠ omitted) ∧
      ∀ i j, DepthTwoExtremalOrder.lower (r := r) (lo i) < DepthTwoExtremalOrder.upper (hi j) := by
  rcases DepthTwoExtremalOrder.cases omitted with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · let lo : Fin 2 ↪ Fin 3 := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    let hi : Fin 5 ↪ Fin 6 := ⟨fun j => j.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun n : Fin 6 => n.val) h)⟩
    refine ⟨lo, hi, ?_, fun j h => DepthTwoExtremalOrder.lower_ne_upper i (hi j) h.symm, ?_⟩
    · intro j h
      have move : lo j = i := Sum.inl.inj h
      exact Fin.succAbove_ne i j move
    · intro a b
      exact (DepthTwoExtremalOrder.lower_lt_upper _ _).mpr (Or.inr (b.isLt.trans_le enough))
  · let lo : Fin 2 ↪ Fin 3 := ⟨fun i => i.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun n : Fin 3 => n.val) h)⟩
    let hi : Fin 5 ↪ Fin 6 := ⟨j.succAbove, Fin.succAbove_right_injective⟩
    refine ⟨lo, hi, fun i => DepthTwoExtremalOrder.lower_ne_upper (lo i) j, ?_, ?_⟩
    · intro i h
      have move : hi i = j := Sum.inr.inj h
      exact Fin.succAbove_ne j i move
    · intro a b
      exact (DepthTwoExtremalOrder.lower_lt_upper _ _).mpr (Or.inl a.isLt)

private theorem avoiding_bipartite_split {r : Nat} (enough : 5 ≤ r) (omitted : DepthTwoExtremalOrder 6 r) :
    ∃ incl : BipartiteTwoOrder 5 →o DepthTwoExtremalOrder 6 r,
      ∃ fold : DepthTwoExtremalOrder 6 r →o BipartiteTwoOrder 5,
        Function.LeftInverse fold incl ∧ ∀ x, incl x ≠ omitted := by
  classical
  obtain ⟨lo, hi, avoidsLow, avoidsHigh, edges⟩ := select_two_five enough omitted
  let incl : BipartiteTwoOrder 5 →o DepthTwoExtremalOrder 6 r :=
    ⟨Sum.elim (fun i => DepthTwoExtremalOrder.lower (lo i))
        (fun j => DepthTwoExtremalOrder.upper (hi j)), by
      intro x y h
      induction x using DiscreteMaxima.cases with
      | hb i =>
        induction y using DiscreteMaxima.cases with
        | hb j =>
          have same := (bipartiteTwoBase_discrete i j).mp ((DiscreteMaxima.base_le_base i j).mp h)
          subst j
          exact le_rfl
        | ha j => exact (edges i j).le
      | ha i =>
        induction y using DiscreteMaxima.cases with
        | hb j => exact (DiscreteMaxima.not_apex_le_base i j h).elim
        | ha j =>
          have same := (DiscreteMaxima.apex_le_apex i j).mp h
          subst j
          exact le_rfl⟩
  let _ : Nonempty (CategoryOrder bipartiteTwoBase) := ⟨(0 : Fin 2)⟩
  let fold : DepthTwoExtremalOrder 6 r →o BipartiteTwoOrder 5 :=
    ⟨Sum.elim (fun i => DiscreteMaxima.base (Function.invFun lo i))
        (fun j => DiscreteMaxima.apex (Function.invFun hi j)), by
      intro x y h
      rcases lt_or_eq_of_le h with strict | rfl
      · obtain ⟨i, j, rfl, rfl, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp strict
        exact DiscreteMaxima.base_le_apex _ _
      · exact le_rfl⟩
  refine ⟨incl, fold, ?_, ?_⟩
  · intro x
    induction x using DiscreteMaxima.cases with
    | hb i => exact congrArg DiscreteMaxima.base (Function.leftInverse_invFun lo.injective i)
    | ha j => exact congrArg DiscreteMaxima.apex (Function.leftInverse_invFun hi.injective j)
  · intro x
    induction x using DiscreteMaxima.cases with
    | hb i => exact avoidsLow i
    | ha j => exact avoidsHigh j

private theorem core_retraction {P : Type} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) :
    t ⊆ s ∧ ∃ f : s →o t, ∀ x : s, x.val ∈ t → (f x).val = x.val := by
  induction path with
  | done s => exact ⟨fun _ h => h, OrderHom.id, fun _ _ => rfl⟩
  | @step s t x beat tail ih =>
    obtain ⟨contained, rest, fixed⟩ := ih
    obtain ⟨step, stepFixed, _⟩ := beatDeletion_orderRetract beat
    let iso := eraseSubtypeOrderIso x
    let transfer : {y : s // y ≠ x} →o (s.erase x.val : Finset P) := ⟨iso, iso.monotone⟩
    refine ⟨contained.trans (Finset.erase_subset _ _), rest.comp (transfer.comp step), ?_⟩
    intro y survives
    have included := contained survives
    have other : y ≠ x := fun eq => (Finset.mem_erase.mp included).1 (congrArg Subtype.val eq)
    have value : (transfer (step y)).val = y.val := congrArg Subtype.val (stepFixed y other)
    exact (fixed (transfer (step y)) (value.symm ▸ survives)).trans value

/-- A two-minimum, five-apex retract of an ordinary core gives a lower bound
for a puncture whenever the included points avoid its marked point. -/
theorem target_floor_of_core_retraction {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t) (mark : P)
    (incl : BipartiteTwoOrder 5 →o t) (project : t →o BipartiteTwoOrder 5)
    (left : Function.LeftInverse project incl) (skips : ∀ x, (incl x).val ≠ mark)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet {x : P // x ≠ mark}) b) :
    5 ≤ b := by
  obtain ⟨_, coreFold, fixed⟩ := core_retraction path
  let sectionMap : BipartiteTwoOrder 5 →o {p : P // p ≠ mark} :=
    ⟨fun x => ⟨(incl x).val, skips x⟩, fun _ _ h => incl.monotone h⟩
  let retractMap : {p : P // p ≠ mark} →o BipartiteTwoOrder 5 :=
    ⟨fun x => project (coreFold ⟨x.val, Finset.mem_univ _⟩),
      fun _ _ h => project.monotone (coreFold.monotone h)⟩
  have inverse : Function.LeftInverse retractMap sectionMap := by
    intro x
    have fixes : coreFold ⟨(incl x).val, Finset.mem_univ _⟩ = incl x :=
      Subtype.ext (fixed _ (incl x).property)
    change project (coreFold ⟨(incl x).val, Finset.mem_univ _⟩) = x
    rw [fixes, left x]
  have smaller := cover.of_retraction (WithLowerSet.map sectionMap) (WithLowerSet.map retractMap)
    (by ext z; exact inverse z)
  exact Nat.le_of_not_gt (fun tooSmall =>
    (bipartiteTwoOrder_categoryTriple 5 (by decide)).2.2.2 b tooSmall smaller)

/-- From any ordinary beating down to a nine-point deep ordinary-six core, the
deletion of any mark has a retract with two minima and five common maxima. -/
theorem nine_point_core_target_floor {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t) (clean : NoBeat t)
    (width : Nat.card t = 9) (linked : orderComponentCount t = 1)
    (before : OrderCategoryDepthAt t 2 2 6 2) (mark : P) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {x : P // x ≠ mark}) b) :
    5 ≤ b := by
  classical
  obtain ⟨r, within, order, ⟨labels⟩⟩ := nine_point_deep_six_seed t clean linked before width
  have enough : 5 ≤ r := by rcases within with rfl | rfl <;> decide
  have bound : r ≤ 6 := by rcases within with rfl | rfl <;> decide
  let model : DepthTwoExtremalOrder 6 r ≃o t :=
    (seedOrderIso order (seed_shape_six r bound).2).trans labels
  let omitted : DepthTwoExtremalOrder 6 r :=
    if h : mark ∈ t then model.symm ⟨mark, h⟩ else DepthTwoExtremalOrder.lower 0
  obtain ⟨incl, project, left, avoid⟩ := avoiding_bipartite_split enough omitted
  have skips (x : BipartiteTwoOrder 5) : (model (incl x)).val ≠ mark := by
    intro equals
    have inside : mark ∈ t := equals ▸ (model (incl x)).property
    exact avoid x (by
      change incl x = dite (mark ∈ t) _ _
      rw [dif_pos inside]
      apply model.injective
      rw [model.apply_symm_apply]
      exact Subtype.ext equals)
  let insert : BipartiteTwoOrder 5 →o t := ⟨fun x => model (incl x), fun _ _ h => model.monotone (incl.monotone h)⟩
  let fold : t →o BipartiteTwoOrder 5 :=
    ⟨fun x => project (model.symm x), fun _ _ h => project.monotone (model.symm.monotone h)⟩
  refine target_floor_of_core_retraction path mark insert fold ?_ skips cover
  intro w
  change project (model.symm (model (incl w))) = w
  rw [model.symm_apply_apply, left w]

#print axioms target_floor_of_core_retraction
#print axioms nine_point_core_target_floor

end FiniteTopology.MarkedOrder.T11DeepSixFour
