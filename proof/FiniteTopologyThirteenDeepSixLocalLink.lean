module

public import FiniteTopologyModernDeepSix13NoBeatShape427
import all FiniteTopologyModernTwoMiddleDeepLink
import all FiniteTopologySmallLSComponents
import Mathlib.Order.Preorder.Finite
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The link arguments need only exclude upward beats above the mark
and downward beats below it. Beats dominated by the mark can remain.
This specializes the extremal and upper-link arguments to those local hypotheses. -/

namespace FiniteTopology

open Set Topology ObstructionStructure
open private comparablePath_of_contractible_upperSet from FiniteTopologyModernTwoMiddleDeepLink

open private not_two_common_maxima_in_contractible_upper from FiniteTopologyModernTwoMiddleDeepLink

universe u

def UpClear {P : Type u} [PartialOrder P] (x : P) : Prop :=
  ∀ y : P, x ≤ y → ¬ UpBeat y

def DownClear {P : Type u} [PartialOrder P] (x : P) : Prop :=
  ∀ y : P, y ≤ x → ¬ DownBeat y

theorem local_incomparable_middles
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (core : UpClear x)
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    ∃ v w : P, (x < v ∧ IsMiddle v) ∧ (x < w ∧ IsMiddle w) ∧ ¬ v ≤ w ∧ ¬ w ≤ v := by
  classical
  let U := {y : P // x < y}
  let M : Set P := {y | x < y ∧ IsMiddle y}
  letI : ContractibleSpace (WithUpperSet U) := contractible
  obtain ⟨point⟩ : Nonempty (WithUpperSet U) := inferInstance
  let w : U := point.ofUpperSet
  have noLeast : ¬ ∀ v : U, w ≤ v := by
    intro all
    exact core x le_rfl ⟨w.val,w.property,fun v xv => all ⟨v,xv⟩⟩
  obtain ⟨v,hv⟩ := not_forall.mp noLeast
  letI : Nontrivial U := ⟨⟨w,v,fun same => hv same.le⟩⟩
  obtain ⟨a, beat | beat⟩ := exists_beat_of_contractible U contractible
  · obtain ⟨b, ab, least⟩ := beat
    exact (core a.val a.property.le ⟨b.val,ab,fun c ac =>
      least ⟨c,a.property.trans ac⟩ ac⟩).elim
  · obtain ⟨b, ba, _⟩ := beat
    have bIn : b.val ∈ M :=
      ⟨b.property, ⟨fun min => min.not_lt b.property,fun max => max.not_lt (show b.val < a.val from ba)⟩⟩
    by_contra! noPair
    obtain ⟨m, mIn, minimum⟩ := (Set.toFinite M).exists_minimalFor id M ⟨b.val,bIn⟩
    have leastMid (w : P) (wIn : w ∈ M) : m ≤ w := by
      by_cases hm : m ≤ w
      · exact hm
      · exact minimum wIn (noPair m w mIn wIn hm)
    refine core x le_rfl ⟨m,mIn.1,fun w xw => ?_⟩
    by_contra outside
    have wMax : IsMax w := by
      by_contra notMax
      exact outside (leastMid w ⟨xw,⟨fun min => min.not_lt xw, notMax⟩⟩)
    let wU : U := ⟨w,xw⟩
    let mU : U := ⟨m,mIn.1⟩
    have isolated (c : U) (edge : wU ≤ c ∨ c ≤ wU) : wU = c := by
      rcases edge with edge | edge
      · exact Subtype.ext (wMax.eq_of_le edge)
      · rcases lt_or_eq_of_le edge with strict | eq
        · have strict' : c.val < w := strict
          have middle' : c.val ∈ M := ⟨c.property,
              ⟨fun min => min.not_lt c.property, fun max => max.not_lt strict'⟩⟩
          exact (outside ((leastMid c.val middle').trans strict'.le)).elim
        · exact eq.symm
    have path : Relation.ReflTransGen (fun i j : U => i ≤ j ∨ j ≤ i) wU mU :=
      comparablePath_of_contractible_upperSet contractible wU mU
    have fixed {c : U} (walk : Relation.ReflTransGen (fun i j : U => i ≤ j ∨ j ≤ i) wU c) :
        wU = c := by
      induction walk with
      | refl => rfl
      | @tail i j _ edge ih => exact isolated j (ih.symm ▸ edge)
    exact outside (congrArg Subtype.val (fixed path).symm).le

theorem local_weak_extremal_of_middle_le_two
    {P : Type u} [PartialOrder P] [Fintype P] {x : P} (core : UpClear x) (down : DownClear x)
    (few : (middle P).card ≤ 2) (weak : IsWeakPoint x) : IsMin x ∨ IsMax x := by
  classical
  by_contra! no
  have xMid : x ∈ middle P := mem_middle.mpr no
  rcases weak with below | above
  · have dualCore : UpClear (OrderDual.toDual x) := fun y h => down (OrderDual.ofDual y) h
    have dualAbove : ContractibleSpace (WithUpperSet {y : Pᵒᵈ // OrderDual.toDual x < y}) :=
      (contractible_upperSet_orderDual_iff {y : P // y < x}).mpr below
    obtain ⟨v,w,⟨vx,vMid⟩,⟨wx,wMid⟩,different,_⟩ :=
      local_incomparable_middles dualCore dualAbove
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid.symm) (mem_middle.mpr wMid.symm)
      (show OrderDual.ofDual v < x from vx).ne.symm (show OrderDual.ofDual w < x from wx).ne.symm
      (show OrderDual.ofDual v ≠ OrderDual.ofDual w from fun eq => different eq.symm.le)
    omega
  · obtain ⟨v,w,⟨xv,vMid⟩,⟨xw,wMid⟩,different,_⟩ :=
      local_incomparable_middles core above
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid) (mem_middle.mpr wMid)
      xv.ne xw.ne (fun eq => different eq.le)
    omega

theorem local_twoMiddleUpperLink {P : Type u} [PartialOrder P] [Fintype P]
    {x : P} (core : UpClear x) (few : (middle P).card ≤ 2)
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    Nonempty (TwoMiddleUpperLink x) := by
  classical
  obtain ⟨l,r,⟨xl,lm⟩,⟨xr,rm⟩,lr,rl⟩ :=
    local_incomparable_middles core contractible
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

#print axioms local_incomparable_middles
#print axioms local_weak_extremal_of_middle_le_two
#print axioms local_twoMiddleUpperLink

end FiniteTopology
