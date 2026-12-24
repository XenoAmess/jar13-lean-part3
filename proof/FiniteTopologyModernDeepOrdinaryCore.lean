module

public import FiniteTopologyLSDepthTwoExtremalModel
public import FiniteTopologyModernSharpDropProof
public import FiniteTopologyDeepEightUniversalMinima
public import FiniteTopologyDeepEightOrdinaryBeatPath

public section

set_option linter.style.haveILetI false

namespace FiniteTopology

open Topology ObstructionStructure

universe u

private theorem exists_distinguished_minimum {P : Type u} [PartialOrder P] [Fintype P]
    (core : NoBeat P) (noIsolated : ∀ x : P, ¬ (IsMin x ∧ IsMax x))
    (three : (minima P).card = 3)
    (common : ∀ a b : P, IsMax a → IsMax b → a ≠ b →
      ∃ x y : P, x ≠ y ∧ IsMin x ∧ IsMin y ∧ x < a ∧ x < b ∧ y < a ∧ y < b) :
    ∃ t : ↥(minima P), ∀ i : ↥(minima P), i ≠ t →
      ∀ j : ↥(maxima P), i.val < j.val := by
  classical
  by_cases complete : ∀ i : ↥(minima P), ∀ j : ↥(maxima P), i.val < j.val
  · let t : ↥(minima P) := (Finset.equivFinOfCardEq three).symm (2 : Fin 3)
    exact ⟨t, fun i _ j => complete i j⟩
  simp only [not_forall] at complete
  obtain ⟨t, h, missing⟩ := complete
  refine ⟨t, fun i distinct j => ?_⟩
  have hMax := mem_maxima.mp h.property
  have jMax := mem_maxima.mp j.property
  have choose : ∃ x y : P, x ≠ y ∧ IsMin x ∧ IsMin y ∧ x < h.val ∧
      x < j.val ∧ y < h.val ∧ y < j.val := by
    by_cases same : j = h
    · subst j
      obtain ⟨x, y, xy, xmin, ymin, xh, yh⟩ :=
        exists_two_minima_below core (fun hm => noIsolated h.val ⟨hm, hMax⟩)
      exact ⟨x, y, xy, xmin, ymin, xh, xh, yh, yh⟩
    · exact common h.val j.val hMax jMax (fun e => same (Subtype.ext e.symm))
  obtain ⟨x, y, xy, xMin, yMin, xh, xj, yh, yj⟩ := choose
  have tx : t.val ≠ x := fun e => missing (e.symm ▸ xh)
  have ty : t.val ≠ y := fun e => missing (e.symm ▸ yh)
  have small : ({t.val, x, y} : Finset P) ⊆ minima P := by
    intro v belongs
    simp only [Finset.mem_insert, Finset.mem_singleton] at belongs
    rcases belongs with rfl | rfl | rfl
    · exact t.property
    · exact mem_minima.mpr xMin
    · exact mem_minima.mpr yMin
  have all : ({t.val, x, y} : Finset P) = minima P := Finset.eq_of_subset_of_card_le small
    (by rw [three]; simp [tx, ty, xy])
  have member : i.val ∈ ({t.val, x, y} : Finset P) :=
    (congrArg (fun F : Finset P => i.val ∈ F) all).mpr i.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with same | same | same
  · exact False.elim (distinct (Subtype.ext same))
  · exact same.symm ▸ xj
  · exact same.symm ▸ yj


private theorem max_label_split {B : Type u} [Finite B] (D : Set B) {d : Nat}
    (total : Nat.card B = d) :
    ∃ label : B ≃ Fin d, ∀ x : B, x ∈ D ↔ (label x).val < Nat.card D := by
  classical
  let r := Nat.card D
  let k := Nat.card (↑Dᶜ : Type u)
  let split : D ⊕ (↑Dᶜ : Type u) ≃ B := Equiv.Set.sumCompl D
  have count := Nat.card_congr split
  rw [Nat.card_sum, total] at count
  let low : D ≃ Fin r := Finite.equivFinOfCardEq rfl
  let high : (↑Dᶜ : Type u) ≃ Fin k := Finite.equivFinOfCardEq rfl
  let joined : Fin r ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr count)
  let label : B ≃ Fin d := (split.symm.trans (low.sumCongr high)).trans joined
  refine ⟨label, ?_⟩
  intro x
  obtain ⟨i | i, rfl⟩ := split.surjective x
  · have selected : split (Sum.inl i) ∈ D := i.property
    have index : (label (split (Sum.inl i))).val = (low i).val := by
      simp [label, joined]
    rw [index]
    exact iff_of_true selected (low i).isLt
  · have rejected : split (Sum.inr i) ∉ D := i.property
    have index : (label (split (Sum.inr i))).val = r + (high i).val := by
      simp [label, joined]
    rw [index]
    exact iff_of_false rejected (by omega)

private theorem extrema_equiv {P : Type u} [PartialOrder P] [Fintype P]
    (noIsolated : ∀ x : P, ¬ (IsMin x ∧ IsMax x)) (none : middle P = ∅) :
    ∃ labels : ↥(minima P) ⊕ ↥(maxima P) ≃ P,
      (∀ i : ↥(minima P), labels (Sum.inl i) = i.val) ∧
      (∀ j : ↥(maxima P), labels (Sum.inr j) = j.val) := by
  classical
  let f : ↥(minima P) ⊕ ↥(maxima P) → P := Sum.elim Subtype.val Subtype.val
  have injective : Function.Injective f := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · change a.val = b.val at same
      exact False.elim (noIsolated a.val ⟨mem_minima.mp a.property,
        same.symm ▸ mem_maxima.mp b.property⟩)
    · change a.val = b.val at same
      exact False.elim (noIsolated a.val ⟨same.symm ▸ mem_minima.mp b.property,
        mem_maxima.mp a.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have onto : Function.Surjective f := by
    intro x
    by_cases low : IsMin x
    · exact ⟨.inl ⟨x, mem_minima.mpr low⟩, rfl⟩
    have high : IsMax x := by
      by_contra refused
      have mid : x ∈ middle P := mem_middle.mpr ⟨low, refused⟩
      simp [none] at mid
    exact ⟨.inr ⟨x, mem_maxima.mpr high⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨injective, onto⟩, fun _ => rfl, fun _ => rfl⟩

/-- At the sharp connected deep ordinary budget, the beat-free core has the
three-minimum normal form. -/
theorem deep_ordinary_add_three_is_extremal
    (P : Type u) [PartialOrder P] [Fintype P] [Nonempty P]
    (core : NoBeat P) (noIso : ∀ x : P, ¬ (IsMin x ∧ IsMax x))
    {d : Nat} (large : 2 ≤ d)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) d)
    (size : Fintype.card P = d + 3)
    (failed : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) 2) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ d ∧ Nonempty (P ≃o DepthTwoExtremalOrder d r) := by
  classical
  have largeMax : d ≤ (maxima P).card := Nat.le_of_not_gt
    (fun small => ordinary.2 _ small categoricalCover_by_maximal_downsets)
  have minimum := deep_noBeat_minima_ge_three core noIso failed
  have levels := card_levels_without_isolated noIso
  have three : (minima P).card = 3 := by omega
  have maxCard : (maxima P).card = d := by omega
  have height : HeightLEOne P := by
    intro x y z xy yz
    have middle : y ∈ middle P := mem_middle.mpr
      ⟨fun h => h.not_lt xy, fun h => h.not_lt yz⟩
    have count := Finset.card_pos.mpr ⟨y, middle⟩
    omega
  have none : middle P = ∅ := by
    apply Finset.card_eq_zero.mp
    have count := card_levels_without_isolated noIso
    omega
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
  have total : Nat.card H = d :=
    Nat.card_eq_fintype_card.trans ((Fintype.card_coe (maxima P)).trans maxCard)
  have within : r ≤ d := by
    rw [← total]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨j₁, j₂, distinct, hj₁, hj₂, edge₁, edge₂⟩ :=
    exists_two_maxima_above core (fun high => noIso t.val ⟨mem_minima.mp t.property, high⟩)
  have two : 2 ≤ r := by
    let a : incident := ⟨⟨j₁, mem_maxima.mpr hj₁⟩, edge₁⟩
    let b : incident := ⟨⟨j₂, mem_maxima.mpr hj₂⟩, edge₂⟩
    have hb : a ≠ b := fun eq => distinct (congrArg (fun y : incident => y.val.val) eq)
    letI : Nontrivial incident := ⟨⟨a, b, hb⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨hi, hi_order⟩ := max_label_split incident total
  obtain ⟨part, partLow, partHigh⟩ := extrema_equiv noIso none
  let e := (Finset.equivFinOfCardEq three).symm
  let lo : Fin 3 ≃ ↥(minima P) := (Equiv.swap (2 : Fin 3) (e.symm t)).trans e
  have third : lo 2 = t := by simp [lo]
  have lo_order (i : Fin 3) (j : Fin d) :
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
  let relabel : DepthTwoExtremalOrder d r ≃ P := (lo.sumCongr hi.symm).trans part
  have lowVal (i : Fin 3) : relabel (DepthTwoExtremalOrder.lower i) = (lo i).val := partLow _
  have highVal (j : Fin d) : relabel (DepthTwoExtremalOrder.upper j) = (hi.symm j).val := partHigh _
  have edges {x y : DepthTwoExtremalOrder d r} : relabel x < relabel y ↔ x < y := by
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


/-- A connected order of ordinary category at least two and stable two-depth at least two
has an ordinary beat core of size at least its ordinary category plus three. -/
theorem deep_ordinary_beat_core_at_least_add_three {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P]
    {d j : Nat} (large : 2 ≤ d) (deep : 2 ≤ j) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 d j) :
    ∃ t : Finset P, NoBeat t ∧ OrdinaryBeatPath (Finset.univ : Finset P) t ∧
      orderComponentCount t = 1 ∧ OrderCategoryDepthAt t 2 2 d j ∧
      d + 3 ≤ Fintype.card t ∧ Fintype.card t ≤ Fintype.card P ∧
      (Fintype.card t = d + 3 → ∃ r : Nat, 2 ≤ r ∧ r ≤ d ∧
        Nonempty (↥t ≃o DepthTwoExtremalOrder d r)) := by
  classical
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨t, core, path⟩ := exists_ordinary_beat_core (Finset.univ : Finset P)
  have carried := path.profile (profile.of_orderIso full)
  have linked : orderComponentCount t = 1 :=
    path.components.symm.trans ((orderComponentCount_congr full).trans connected)
  have maxs : d ≤ (maxima t).card :=
    Nat.le_of_not_gt (fun small => carried.1.2 _ small categoricalCover_by_maximal_downsets)
  have cardMax := Finset.card_le_univ (maxima t)
  letI : Nontrivial (↥t) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty (↥t) := inferInstance
  have conn := (orderComponentCount_eq_one_iff_connected base).mp linked
  have noIso := nontrivial_connected_no_isolated base conn
  have fails : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision t)) 2 := by
    intro cover
    have first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision t 1)) 2 := cover
    have bound := (leastStableSubdivisionDepth_le_iff carried.2.2.1 1).mpr
      ⟨first, carried.2.2.1.2 1⟩
    rw [carried.2.2.2] at bound
    omega
  have minCount := deep_noBeat_minima_ge_three core noIso fails
  have total := card_levels_without_isolated noIso
  have upper : Fintype.card (↥t) ≤ Fintype.card P :=
    (Fintype.card_coe t).trans_le (Finset.card_le_univ t)
  refine ⟨t, core, path, linked, carried, by omega, upper, fun equal => ?_⟩
  exact deep_ordinary_add_three_is_extremal t core noIso large carried.1 equal fails

#print axioms deep_ordinary_add_three_is_extremal
#print axioms deep_ordinary_beat_core_at_least_add_three

end FiniteTopology
