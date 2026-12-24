module

public import FiniteTopologyElevenDeepSixFourCoreBoundary
public import FiniteTopologyDeepEightElevenSeedForms
public import FiniteTopologyLSDepthTwoExtremalCategories
import all FiniteTopologyDeepEightElevenPointModel

@[expose] public section

namespace FiniteTopology.MarkedOrder.T11DeepSixFour

open Topology ObstructionStructure DeepEightSeedForms

private theorem seed_shape_six (r : Nat) (bound : r ≤ 6) :
    orderCheck 9 (rowsForSeed 6 r) = true ∧ shapeForSeed 6 r = true := by
  interval_cases r <;> decide +kernel

/-- A nine-point beat-free connected core of a deep ordinary-six source is extremal. -/
theorem nine_point_deep_six_is_extremal
    (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (core : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 6 2) (size : Nat.card P = 9) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ 6 ∧ Nonempty (P ≃o DepthTwoExtremalOrder 6 r) := by
  classical
  have ordinary := profile.1
  have largeMax : 6 ≤ (maxima P).card := Nat.le_of_not_gt
    (fun small => ordinary.2 _ small categoricalCover_by_maximal_downsets)
  have size' : Fintype.card P = 9 := by simpa only [Nat.card_eq_fintype_card] using size
  let _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty P := inferInstance
  have noIso := nontrivial_connected_no_isolated base
    ((orderComponentCount_eq_one_iff_connected base).mp connected)
  have failed := firstCoverDenied_of_stable_depth_two profile
  have enoughMin := deep_noBeat_minima_ge_three core noIso failed
  have count := card_levels_without_isolated noIso
  have three : (minima P).card = 3 := by omega
  have maxCard : (maxima P).card = 6 := by omega
  have none : middle P = ∅ := Finset.card_eq_zero.mp (by omega)
  have height : HeightLEOne P := by
    intro a b c ab bc
    have inside : b ∈ middle P :=
      mem_middle.mpr ⟨fun h => h.not_lt ab, fun h => h.not_lt bc⟩
    exact (Finset.notMem_empty b) (none ▸ inside)
  have recast : HasOrdinaryCategory (WithLowerSet P) (maxima P).card := maxCard.symm ▸ ordinary
  obtain ⟨a, b, am, bm, different, every⟩ :=
    two_universal_minima_of_saturated_height_one core height noIso three (by omega) recast
  have common (x y : P) (xmax : IsMax x) (ymax : IsMax y) (_ne : x ≠ y) :
      ∃ a b : P, a ≠ b ∧ IsMin a ∧ IsMin b ∧ a < x ∧ a < y ∧ b < x ∧ b < y :=
    ⟨a,b,different,am,bm,(every x xmax).1,(every y ymax).1,(every x xmax).2,(every y ymax).2⟩
  obtain ⟨t, universal⟩ := exists_distinguished_minimum core noIso three common
  let H := ↥(maxima P)
  let incident : Set H := {j | t.val < j.val}
  let r := Nat.card incident
  have total : Nat.card H = 6 :=
    Nat.card_eq_fintype_card.trans ((Fintype.card_coe (maxima P)).trans maxCard)
  have within : r ≤ 6 := by
    rw [← total]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨j₁, j₂, distinct, hj₁, hj₂, edge₁, edge₂⟩ :=
    exists_two_maxima_above core (fun high => noIso t.val ⟨mem_minima.mp t.property, high⟩)
  have two : 2 ≤ r := by
    let a : incident := ⟨⟨j₁, mem_maxima.mpr hj₁⟩, edge₁⟩
    let b : incident := ⟨⟨j₂, mem_maxima.mpr hj₂⟩, edge₂⟩
    have hb : a ≠ b := fun eq => distinct (congrArg (fun y : incident => y.val.val) eq)
    let _ : Nontrivial incident := ⟨⟨a, b, hb⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨hi, hi_order⟩ := max_label_split incident total
  obtain ⟨part, partLow, partHigh⟩ := extrema_equiv noIso none
  let e := (Finset.equivFinOfCardEq three).symm
  let lo : Fin 3 ≃ ↥(minima P) := (Equiv.swap (2 : Fin 3) (e.symm t)).trans e
  have third : lo 2 = t := by simp [lo]
  have lo_order (i : Fin 3) (j : Fin 6) :
      (lo i).val < (hi.symm j).val ↔ i.val < 2 ∨ j.val < r := by
    by_cases bottom : i = 2
    · subst i
      rw [third]
      have indexed := hi_order (hi.symm j)
      rw [hi.apply_symm_apply] at indexed
      change t.val < (hi.symm j).val ↔ j.val < r at indexed
      exact indexed.trans (by simp)
    · have small : i.val < 2 := by
        have diff : i.val ≠ 2 := fun eq => bottom (Fin.ext eq)
        omega
      exact iff_of_true (universal _ (fun eq => bottom (lo.injective (eq.trans third.symm))) _)
        (Or.inl small)
  let relabel : DepthTwoExtremalOrder 6 r ≃ P := (lo.sumCongr hi.symm).trans part
  have lowVal (i : Fin 3) : relabel (DepthTwoExtremalOrder.lower i) = (lo i).val := partLow _
  have highVal (j : Fin 6) : relabel (DepthTwoExtremalOrder.upper j) = (hi.symm j).val := partHigh _
  have edges {x y : DepthTwoExtremalOrder 6 r} : relabel x < relabel y ↔ x < y := by
    rcases DepthTwoExtremalOrder.cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases DepthTwoExtremalOrder.cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lowVal, lowVal]
      exact iff_of_false (mem_minima.mp (lo j).property).not_lt
        (fun h => by
          obtain ⟨_, k, _, upper, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper j k upper)
    · rw [lowVal, highVal, DepthTwoExtremalOrder.lower_lt_upper]
      exact lo_order i j
    · rw [highVal, lowVal]
      exact iff_of_false (mem_maxima.mp (hi.symm i).property).not_lt
        (fun h => by
          obtain ⟨k, _, lower, _, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper k i lower.symm)
    · rw [highVal, highVal]
      exact iff_of_false (mem_maxima.mp (hi.symm i).property).not_lt
        (fun h => by
          obtain ⟨k, _, lower, _, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper k i lower.symm)
  exact ⟨r, two, within, ⟨(OrderIso.ofRelIsoLT ⟨relabel, edges⟩).symm⟩⟩

private def includeNine (i : Fin 9) : Fin 11 := i.castLE (by decide)

private def foldEleven (i : Fin 11) : Fin 9 :=
  if within : i.val < 9 then ⟨i.val, within⟩ else 8

private theorem small_seed_retract (r : Nat) (small : 2 ≤ r) (bound : r ≤ 4)
    (large : StrictOrder 11 (rowsForSeed 8 r)) (smallOrder : StrictOrder 9 (rowsForSeed 6 r)) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (CategoryOrder smallOrder))) 2 := by
  classical
  have forward : ∀ i j : Fin 9,
      (i = j ∨ strict (rowsForSeed 6 r) i.val j.val = true) →
      (includeNine i = includeNine j ∨
        strict (rowsForSeed 8 r) (includeNine i).val (includeNine j).val = true) := by
    interval_cases r <;> decide +kernel
  have backward : ∀ i j : Fin 11,
      (i = j ∨ strict (rowsForSeed 8 r) i.val j.val = true) →
      (foldEleven i = foldEleven j ∨
        strict (rowsForSeed 6 r) (foldEleven i).val (foldEleven j).val = true) := by
    interval_cases r <;> decide +kernel
  let incl : CategoryOrder smallOrder →o CategoryOrder large :=
    ⟨includeNine, fun _ _ h => forward _ _ h⟩
  let fold : CategoryOrder large →o CategoryOrder smallOrder :=
    ⟨foldEleven, fun _ _ h => backward _ _ h⟩
  have split : fold.comp incl = OrderHom.id := by
    apply DFunLike.ext
    intro i
    change foldEleven (includeNine i) = i
    unfold foldEleven
    rw [dif_pos (show (includeNine i).val < 9 from i.isLt)]
    exact Fin.ext rfl
  let inclSd := barycentricMap incl
  let foldSd := barycentricMap fold
  apply (seed_not_deep_below_five small bound large).of_retraction
    (WithLowerSet.map inclSd) (WithLowerSet.map foldSd)
  have sdSplit : foldSd.comp inclSd = OrderHom.id := by
    change (barycentricMap fold).comp (barycentricMap incl) = OrderHom.id
    rw [← barycentricMap_comp, split, barycentricMap_id]
  apply DFunLike.ext
  intro s
  exact congrArg (fun e : BarycentricSubdivision (CategoryOrder smallOrder) →o
      BarycentricSubdivision (CategoryOrder smallOrder) => e s) sdSplit

/-- At the nine-point budget only the two original ordinary-six extremal seeds remain. -/
theorem nine_point_deep_six_seed
    (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (core : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 6 2) (size : Nat.card P = 9) :
    ∃ r : Nat, (r = 5 ∨ r = 6) ∧ ∃ order : StrictOrder 9 (rowsForSeed 6 r),
      Nonempty (CategoryOrder order ≃o P) := by
  classical
  obtain ⟨r, low, high, ⟨model⟩⟩ := nine_point_deep_six_is_extremal P core connected profile size
  let order := orderCheck_sound (seed_shape_six r high).1
  let labels := (seedOrderIso order (seed_shape_six r high).2).symm.trans model.symm
  have atLeastFive : 5 ≤ r := by
    by_contra! small
    let bigger := orderCheck_sound (seedRowsChecked r (by omega)).1
    have first := small_seed_retract r low (by omega) bigger order
    exact (firstCoverDenied_of_stable_depth_two profile)
      (first.of_homeomorph (lowerSetHomeomorph (barycentricOrderIso labels.symm)))
  exact ⟨r, by omega, order, ⟨labels⟩⟩

#print axioms nine_point_deep_six_is_extremal
#print axioms nine_point_deep_six_seed

end FiniteTopology.MarkedOrder.T11DeepSixFour
