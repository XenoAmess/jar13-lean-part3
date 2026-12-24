module

public import FiniteTopologyModernTwoMiddleDeepLink
import all FiniteTopologyModernTwoMiddleDeepLink
import Mathlib.Order.Preorder.Finite
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure
open private comparablePath_of_contractible_upperSet not_two_common_maxima_in_contractible_upper
  from FiniteTopologyModernTwoMiddleDeepLink

universe u

/-- A connected strict upper link without a least element has two distinct
minimal vertices. Both have successors and are therefore ambient middle points. -/
theorem incomparable_middles_of_contractible_non_upBeat
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (notBeat : ¬ UpBeat x)
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    ∃ v w : P, (x < v ∧ IsMiddle v) ∧ (x < w ∧ IsMiddle w) ∧ ¬ v ≤ w ∧ ¬ w ≤ v := by
  classical
  let U := {y : P // x < y}
  letI : ContractibleSpace (WithUpperSet U) := contractible
  obtain ⟨p⟩ : Nonempty (WithUpperSet U) := inferInstance
  have minimalBelow (w : U) : ∃ v : U, v ≤ w ∧ IsMin v := by
    obtain ⟨v, vw, minimal⟩ := (Set.toFinite (Set.Iic w)).exists_minimalFor id
      (Set.Iic w) ⟨w, le_rfl⟩
    refine ⟨v, vw, ?_⟩
    intro z zv
    exact minimal (show z ∈ Set.Iic w from zv.trans vw) zv
  obtain ⟨v, _, minimalV⟩ := minimalBelow p.ofUpperSet
  have notLeast : ¬ ∀ y : U, v ≤ y := by
    intro all
    exact notBeat ⟨v.val, v.property, fun y xy => all ⟨y, xy⟩⟩
  obtain ⟨z, outside⟩ := not_forall.mp notLeast
  obtain ⟨w, wz, minimalW⟩ := minimalBelow z
  have vw : ¬ v ≤ w := fun e => outside (e.trans wz)
  have wv : ¬ w ≤ v := fun e => vw (minimalV e)
  have notMax (s t : U) (minimal : IsMin s) (different : s ≠ t) : ¬ IsMax s := by
    intro maximal
    have isolated (z : U) (edge : s ≤ z ∨ z ≤ s) : s = z :=
      edge.elim (fun e => le_antisymm e (maximal e)) (fun e => le_antisymm (minimal e) e)
    have reach := comparablePath_of_contractible_upperSet contractible s t
    have fixed {z : U} (trace : (comparabilitySetoid U).r s z) : s = z := by
      induction trace with
      | refl => rfl
      | @tail i j _ edge ih => exact isolated j (ih.symm ▸ edge)
    exact different (fixed reach)
  have middleOf (s : U) (high : ¬ IsMax s) : IsMiddle s.val := by
    refine ⟨fun low => low.not_lt s.property, fun max => high ?_⟩
    intro y sy
    exact max sy
  exact ⟨v.val, w.val, ⟨v.property, middleOf v
      (notMax v w minimalV (fun h => vw h.le))⟩,
    ⟨w.property, middleOf w (notMax w v minimalW (fun h => wv h.le))⟩, vw, wv⟩

theorem nonBeat_weak_extremal_of_middle_le_two
    {P : Type u} [PartialOrder P] [Fintype P] (few : (middle P).card ≤ 2)
    {x : P} (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x)) : IsMin x ∨ IsMax x := by
  classical
  by_contra! no
  have xMid : x ∈ middle P := mem_middle.mpr no
  rcases weak with below | above
  · have dualAbove : ContractibleSpace (WithUpperSet {y : Pᵒᵈ // OrderDual.toDual x < y}) :=
      (contractible_upperSet_orderDual_iff {y : P // y < x}).mpr below
    obtain ⟨v,w,⟨vx,vMid⟩,⟨wx,wMid⟩,different,_⟩ :=
      incomparable_middles_of_contractible_non_upBeat (P := Pᵒᵈ) (x := OrderDual.toDual x)
        (fun h => nonBeat (Or.inr h)) dualAbove
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid.symm) (mem_middle.mpr wMid.symm)
      (show OrderDual.ofDual v < x from vx).ne.symm (show OrderDual.ofDual w < x from wx).ne.symm
      (show OrderDual.ofDual v ≠ OrderDual.ofDual w from fun eq => different eq.symm.le)
    omega
  · obtain ⟨v,w,⟨xv,vMid⟩,⟨xw,wMid⟩,different,_⟩ :=
      incomparable_middles_of_contractible_non_upBeat (fun h => nonBeat (Or.inl h)) above
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid) (mem_middle.mpr wMid)
      xv.ne xw.ne (fun eq => different eq.le)
    omega

theorem twoMiddleUpperLink_of_contractible_non_upBeat {P : Type u} [PartialOrder P] [Fintype P]
    (few : (middle P).card ≤ 2) {x : P} (nonBeat : ¬ UpBeat x)
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    Nonempty (TwoMiddleUpperLink x) := by
  classical
  obtain ⟨l,r,⟨xl,lm⟩,⟨xr,rm⟩,lr,rl⟩ :=
    incomparable_middles_of_contractible_non_upBeat nonBeat contractible
  have mids (y : P) (ym : IsMiddle y) : y = l ∨ y = r := by
    by_contra! different
    have card := card_three_of_mem_distinct (mem_middle.mpr ym) (mem_middle.mpr lm)
      (mem_middle.mpr rm) different.1 different.2 (fun eq => lr eq.le)
    omega
  let U := {y : P // x < y}
  let L : U := ⟨l,xl⟩
  let R : U := ⟨r,xr⟩
  have covers (z : P) (xz : x < z) : l ≤ z ∨ r ≤ z := by
    by_contra! missing
    have zm : IsMax z := by
      by_contra notMax
      exact (mids z ⟨fun min => min.not_lt xz, notMax⟩).elim
        (fun eq => missing.1 eq.ge) (fun eq => missing.2 eq.ge)
    let Z : U := ⟨z,xz⟩
    have isolated (c : U) (edge : Z ≤ c ∨ c ≤ Z) : Z = c := by
      rcases edge with le | ge
      · exact Subtype.ext (zm.eq_of_le le)
      · rcases lt_or_eq_of_le ge with step | eq
        · have cz : c.val < z := step
          exact ((mids c.val ⟨fun min => min.not_lt c.property,fun max => max.not_lt cz⟩).elim
            (fun eq => missing.1 (eq ▸ cz.le)) (fun eq => missing.2 (eq ▸ cz.le))).elim
        · exact eq.symm
    have trace : Relation.ReflTransGen (fun a b : U => a ≤ b ∨ b ≤ a) Z L :=
      comparablePath_of_contractible_upperSet contractible Z L
    have fixed {c : U} (p : Relation.ReflTransGen (fun a b : U => a ≤ b ∨ b ≤ a) Z c) : Z = c := by
      induction p with
      | refl => rfl
      | @tail i j _ edge ih => exact isolated j (ih.symm ▸ edge)
    exact missing.1 (congrArg Subtype.val (fixed trace).symm).le
  obtain ⟨h,lh,rh⟩ : ∃ h : P, l < h ∧ r < h := by
    by_contra! missing
    have invariant {s t : U} (st : s ≤ t) : l ≤ s.val ↔ l ≤ t.val := by
      refine ⟨fun hs => hs.trans st, fun ht => ?_⟩
      rcases lt_or_eq_of_le st with step | eq
      · have actual : s.val < t.val := step
        rcases mids s.val ⟨fun min => min.not_lt s.property, fun max => max.not_lt actual⟩ with a | a
        · exact a.ge
        · have rt : r < t.val := a ▸ actual
          have lt : l < t.val := lt_of_le_of_ne ht (fun eq => rl (eq ▸ rt.le))
          exact (missing t.val lt rt).elim
      · exact eq ▸ ht
    have trace : Relation.ReflTransGen (fun a b : U => a ≤ b ∨ b ≤ a) L R :=
      comparablePath_of_contractible_upperSet contractible L R
    have color {t : U} (p : Relation.ReflTransGen (fun a b : U => a ≤ b ∨ b ≤ a) L t) :
        l ≤ t.val := by
      induction p with
      | refl => exact le_rfl
      | @tail i j _ edge ih =>
        exact edge.elim (fun e => (invariant e).mp ih) (fun e => (invariant e).mpr ih)
    exact lr (color trace)
  exact ⟨⟨l,r,h,xl,xr,lm,rm,lr,rl,lh,rh,mids,covers,fun y ly ry =>
    not_two_common_maxima_in_contractible_upper xl xr lr rl mids contractible ly ry lh rh⟩⟩

#print axioms incomparable_middles_of_contractible_non_upBeat
#print axioms nonBeat_weak_extremal_of_middle_le_two
#print axioms twoMiddleUpperLink_of_contractible_non_upBeat

end FiniteTopology
