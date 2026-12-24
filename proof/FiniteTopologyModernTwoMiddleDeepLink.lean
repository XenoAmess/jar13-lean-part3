module

public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyWeakPointGraph
public import FiniteTopologyWeakIsBeatUniqueMiddle
public import FiniteTopologySmallLSComponents

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology

open Topology ObstructionStructure ContinuousMap

universe u

private theorem comparablePath_of_contractible_upperSet {P : Type*} [PartialOrder P] [Finite P]
    (contractible : ContractibleSpace (WithUpperSet P)) (x y : P) :
    (comparabilitySetoid P).r x y := by
  obtain ⟨b, hom⟩ := (contractible_iff_id_nullhomotopic (WithUpperSet P)).mp contractible
  let base := WithUpperSet.ofUpperSet b
  have maps : (WithUpperSet.map (OrderHom.id : P →o P)).Homotopic
      (WithUpperSet.map (OrderHom.const P base)) := hom
  have fence := upperSet_homotopic_iff_eqvGen_le.mp maps
  have evaluate {f g : P →o P} (steps : Relation.EqvGen (· ≤ ·) f g) (z : P) :
      (comparabilitySetoid P).r (f z) (g z) := by
    induction steps with
    | rel _ _ h => exact Relation.ReflTransGen.single (Or.inl (h z))
    | refl => exact (comparabilitySetoid P).refl _
    | symm _ _ _ ih => exact (comparabilitySetoid P).symm ih
    | trans _ _ _ _ _ left right => exact (comparabilitySetoid P).trans left right
  exact (comparabilitySetoid P).trans (evaluate fence x) ((comparabilitySetoid P).symm (evaluate fence y))

theorem incomparable_middles_in_contractible_strict_upper
    {P : Type u} [PartialOrder P] [Finite P] (core : NoBeat P) {x : P}
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    ∃ v w : P, (x < v ∧ IsMiddle v) ∧ (x < w ∧ IsMiddle w) ∧ ¬ v ≤ w ∧ ¬ w ≤ v := by
  classical
  let U := {y : P // x < y}
  let M : Set P := {y | x < y ∧ IsMiddle y}
  letI : Nontrivial U := by
    apply not_subsingleton_iff_nontrivial.mp
    intro small
    letI := contractible
    obtain ⟨point⟩ : Nonempty (WithUpperSet U) := inferInstance
    let q := WithUpperSet.ofUpperSet point
    exact (core x).1 ⟨q.val,q.property,fun z hz =>
      le_of_eq (congrArg Subtype.val (small.elim q (⟨z,hz⟩ : U)))⟩
  obtain ⟨a, beat | beat⟩ := exists_beat_of_contractible U contractible
  · obtain ⟨b, ab, least⟩ := beat
    exact ((core a.val).1 ⟨b.val,ab,fun c ac =>
      least ⟨c,a.property.trans ac⟩ ac⟩).elim
  · obtain ⟨b, ba, _⟩ := beat
    have bIn : b.val ∈ M :=
      ⟨b.property, ⟨fun min => min.not_lt b.property,fun max => max.not_lt (show b.val < a.val from ba)⟩⟩
    by_contra! noPair
    let search := (Set.toFinite M).toFinset
    obtain ⟨m, minimum⟩ := search.exists_minimal ⟨b.val, by simpa [search] using bIn⟩
    have mIn : m ∈ M := by simpa [search] using minimum.prop
    have leastMid (w : P) (wIn : w ∈ M) : m ≤ w := by
      by_cases hm : m ≤ w
      · exact hm
      · exact minimum.2 (by simpa [search] using wIn) (noPair m w mIn wIn hm)
    refine (core x).1 ⟨m,mIn.1,fun w xw => ?_⟩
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

theorem noBeat_weak_extremal_of_middle_le_two
    {P : Type u} [PartialOrder P] [Fintype P] (core : NoBeat P) (few : (middle P).card ≤ 2)
    {x : P} (weak : IsWeakPoint x) : IsMin x ∨ IsMax x := by
  classical
  by_contra! no
  have xMid : x ∈ middle P := mem_middle.mpr no
  rcases weak with below | above
  · let dualCore : NoBeat Pᵒᵈ := fun y => (core (OrderDual.ofDual y)).symm
    have dualAbove : ContractibleSpace (WithUpperSet {y : Pᵒᵈ // OrderDual.toDual x < y}) :=
      (contractible_upperSet_orderDual_iff {y : P // y < x}).mpr below
    obtain ⟨v,w,⟨vx,vMid⟩,⟨wx,wMid⟩,different,_⟩ :=
      incomparable_middles_in_contractible_strict_upper dualCore dualAbove
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid.symm) (mem_middle.mpr wMid.symm)
      (show OrderDual.ofDual v < x from vx).ne.symm (show OrderDual.ofDual w < x from wx).ne.symm
      (show OrderDual.ofDual v ≠ OrderDual.ofDual w from fun eq => different eq.symm.le)
    omega
  · obtain ⟨v,w,⟨xv,vMid⟩,⟨xw,wMid⟩,different,_⟩ :=
      incomparable_middles_in_contractible_strict_upper core above
    have three := card_three_of_mem_distinct xMid (mem_middle.mpr vMid) (mem_middle.mpr wMid)
      xv.ne xw.ne (fun eq => different eq.le)
    omega

structure TwoMiddleUpperLink {P : Type u} [PartialOrder P] (x : P) where
  left : P
  right : P
  common : P
  x_lt_left : x < left
  x_lt_right : x < right
  left_middle : IsMiddle left
  right_middle : IsMiddle right
  off_left : ¬ left ≤ right
  off_right : ¬ right ≤ left
  left_lt_common : left < common
  right_lt_common : right < common
  middle_cases : ∀ y : P, IsMiddle y → y = left ∨ y = right
  covers : ∀ y : P, x < y → left ≤ y ∨ right ≤ y
  common_unique : ∀ y : P, left < y → right < y → y = common

private theorem not_two_common_maxima_in_contractible_upper
    {P : Type u} [PartialOrder P] [Finite P] {x l r : P}
    (xl : x < l) (xr : x < r) (lr : ¬ l ≤ r) (rl : ¬ r ≤ l)
    (mids : ∀ y : P, IsMiddle y → y = l ∨ y = r)
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y}))
    {a b : P} (la : l < a) (ra : r < a) (lb : l < b) (rb : r < b) :
    a = b := by
  classical
  by_contra distinct
  let U := {y : P // x < y}
  letI : Finite U := inferInstance
  have height : HeightLEOne U := by
    intro p q s pq qs
    have pm : IsMiddle p.val := ⟨fun low => low.not_lt p.property, fun high => high.not_lt pq⟩
    have qm : IsMiddle q.val := ⟨fun low => low.not_lt q.property, fun high => high.not_lt qs⟩
    rcases mids p.val pm with hp | hp <;> rcases mids q.val qm with hq | hq
    · exact pq.ne (Subtype.ext (hp.trans hq.symm))
    · exact lr (hp ▸ hq ▸ pq.le)
    · exact rl (hp ▸ hq ▸ pq.le)
    · exact pq.ne (Subtype.ext (hp.trans hq.symm))
  obtain ⟨charts, categorical, covering⟩ :=
    (ordinary_category_one_of_contractible ((contractible_upperSet_iff_lowerSet U).mp contractible)).1
  have inside (p : WithLowerSet U) : p ∈ charts 0 := by
    obtain ⟨j, hits⟩ := covering p
    exact (Subsingleton.elim j (0 : Fin 1)) ▸ hits
  let left : U := ⟨l,xl⟩
  let right : U := ⟨r,xr⟩
  let first : U := ⟨a,xl.trans la⟩
  let second : U := ⟨b,xl.trans lb⟩
  exact MarkedOrder.TwelveDeepSevenEndpoints.separate_common_predecessors height (categorical 0)
    (fun eq => distinct (congrArg Subtype.val eq))
    (fun eq => lr (congrArg Subtype.val eq).le)
    (show left < first from la) (show left < second from lb)
    (show right < first from ra) (show right < second from rb)
    (inside (WithLowerSet.toLowerSet first)) (inside (WithLowerSet.toLowerSet second))


theorem twoMiddleUpperLink_of_contractible {P : Type u} [PartialOrder P] [Fintype P]
    (core : NoBeat P) (few : (middle P).card ≤ 2) {x : P}
    (contractible : ContractibleSpace (WithUpperSet {y : P // x < y})) :
    Nonempty (TwoMiddleUpperLink x) := by
  classical
  obtain ⟨l,r,⟨xl,lm⟩,⟨xr,rm⟩,lr,rl⟩ :=
    incomparable_middles_in_contractible_strict_upper core contractible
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

structure TwoMiddleSurvivorGeometry {P : Type u} [PartialOrder P] (x : P) where
  base : Fin 2 → P
  base_min : ∀ i, IsMin (base i)
  base_survives : ∀ i, base i ≠ x
  base_injective : Function.Injective base
  hub : P
  hub_max : IsMax hub
  hub_survives : hub ≠ x
  hub_supported : ∃ i, base i ≤ hub
  lower_unique : ∀ y : P, y ≠ x → ¬ IsMax y → ∃! i, base i ≤ y
  tips_all : ∀ y : P, IsMax y → y ≠ hub → ∀ i, base i < y

private theorem allFinTwo {i j : Fin 2} (ij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem TwoMiddleUpperLink.survivorGeometry {P : Type u} [PartialOrder P] [Fintype P]
    {x : P} (link : TwoMiddleUpperLink x) (core : NoBeat P)
    (xMin : IsMin x) (three : (minima P).card = 3)
    (noIso : ∀ y : P, ¬ (IsMin y ∧ IsMax y)) :
    Nonempty (TwoMiddleSurvivorGeometry x) := by
  classical
  let remaining := (minima P).erase x
  have remainingCard : remaining.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_minima.mpr xMin),three]
  let enum := (Fintype.equivFinOfCardEq ((Fintype.card_coe remaining).trans remainingCard)).symm
  let base (i : Fin 2) := (enum i).val
  have baseMin (i : Fin 2) : IsMin (base i) :=
    mem_minima.mp (Finset.mem_erase.mp (enum i).property).2
  have baseSurvives (i : Fin 2) : base i ≠ x := (Finset.mem_erase.mp (enum i).property).1
  have baseInjects : Function.Injective base :=
    fun _ _ eq => enum.injective (Subtype.ext eq)
  have baseCases (y : P) (hm : IsMin y) (hne : y ≠ x) : ∃ i, y = base i := by
    let z : remaining := ⟨y,Finset.mem_erase.mpr ⟨hne,mem_minima.mpr hm⟩⟩
    exact ⟨enum.symm z, (congrArg Subtype.val (enum.apply_symm_apply z)).symm⟩
  have hubMax : IsMax link.common := by
    intro y hy
    rcases lt_or_eq_of_le hy with high | same
    · exact (link.common_unique y (link.left_lt_common.trans high)
        (link.right_lt_common.trans high)).le
    · exact same.ge
  have xHub : x < link.common := link.x_lt_left.trans link.left_lt_common
  have hubSurvives : link.common ≠ x := xHub.ne.symm
  have side {v w top : P} (xv : x < v) (vm : IsMiddle v)
      (middleCases : ∀ y : P, IsMiddle y → y = v ∨ y = w)
      (vt : v < top) (notOther : ¬ w < top) :
      ∃ i j : Fin 2, i ≠ j ∧ base i < v ∧ ¬ base j ≤ v ∧ base j < top := by
    obtain ⟨outside, ot, ov⟩ : ∃ y : P, y < top ∧ ¬ y ≤ v := by
      by_contra! none
      exact (core top).2 ⟨v, vt, none⟩
    have om : IsMin outside := by
      by_contra nonmin
      rcases middleCases outside ⟨nonmin,fun max => max.not_lt ot⟩ with atV | atW
      · exact ov atV.le
      · exact notOther (atW ▸ ot)
    have ox : outside ≠ x := fun same => ov (same.symm ▸ xv.le)
    obtain ⟨j, rfl⟩ := baseCases outside om ox
    obtain ⟨p,q,pq,pm,qm,pv,qv⟩ := exists_two_minima_below core vm.1
    have inside : ∃ y : P, IsMin y ∧ y ≠ x ∧ y < v := by
      by_cases px : p = x
      · exact ⟨q,qm,fun qx => pq (px.trans qx.symm),qv⟩
      · exact ⟨p,pm,px,pv⟩
    obtain ⟨y,ym,yx,yv⟩ := inside
    obtain ⟨i,rfl⟩ := baseCases y ym yx
    exact ⟨i,j,fun eq => ov (eq ▸ yv.le),yv,ov,ot⟩
  have leftCases := link.middle_cases
  have rightCases (y : P) (ym : IsMiddle y) : y = link.right ∨ y = link.left :=
    (leftCases y ym).symm
  have notHubAbove {v : P} (vm : IsMiddle v) : ∃ t : P, v < t ∧ t ≠ link.common := by
    obtain ⟨p,q,pq,_,_,vp,vq⟩ := exists_two_maxima_above core vm.2
    by_cases ph : p = link.common
    · exact ⟨q,vq,fun qh => pq (ph.trans qh.symm)⟩
    · exact ⟨p,vp,ph⟩
  obtain ⟨ltip,llt,ln⟩ := notHubAbove link.left_middle
  obtain ⟨rtip,rrt,rn⟩ := notHubAbove link.right_middle
  have leftOnly : ¬ link.right < ltip := fun h => ln (link.common_unique ltip llt h)
  have rightOnly : ¬ link.left < rtip := fun h => rn (link.common_unique rtip h rrt)
  obtain ⟨li,lj,lij,lib,ljb,_⟩ := side link.x_lt_left link.left_middle leftCases llt leftOnly
  obtain ⟨ri,rj,rij,rib,rjb,_⟩ := side link.x_lt_right link.right_middle rightCases rrt rightOnly
  have leftUnique : ∃! i, base i ≤ link.left :=
    ⟨li,lib.le,fun k b => (allFinTwo lij k).resolve_right (fun eq => ljb (eq ▸ b))⟩
  have rightUnique : ∃! i, base i ≤ link.right :=
    ⟨ri,rib.le,fun k b => (allFinTwo rij k).resolve_right (fun eq => rjb (eq ▸ b))⟩
  have unique (y : P) (yx : y ≠ x) (notMax : ¬ IsMax y) : ∃! i, base i ≤ y := by
    by_cases ym : IsMin y
    · obtain ⟨i,rfl⟩ := baseCases y ym yx
      exact ⟨i,le_rfl,fun j h => baseInjects (ym.eq_of_le h)⟩
    · rcases link.middle_cases y ⟨ym,notMax⟩ with rfl | rfl
      · exact leftUnique
      · exact rightUnique
  have allTips (y : P) (max : IsMax y) (yh : y ≠ link.common) (i : Fin 2) : base i < y := by
    by_cases xy : x < y
    · have leftEq : link.left ≠ y := fun eq => link.left_middle.2 (eq.symm ▸ max)
      have rightEq : link.right ≠ y := fun eq => link.right_middle.2 (eq.symm ▸ max)
      rcases link.covers y xy with led | red
      · have ly : link.left < y := lt_of_le_of_ne led leftEq
        have notR : ¬ link.right < y := fun ry => yh (link.common_unique y ly ry)
        obtain ⟨j,k,jk,jl,_,ky⟩ := side link.x_lt_left link.left_middle leftCases ly notR
        rcases allFinTwo jk i with rfl | rfl
        · exact jl.trans ly
        · exact ky
      · have ry : link.right < y := lt_of_le_of_ne red rightEq
        have notL : ¬ link.left < y := fun ly => yh (link.common_unique y ly ry)
        obtain ⟨j,k,jk,jr,_,ky⟩ := side link.x_lt_right link.right_middle rightCases ry notL
        rcases allFinTwo jk i with rfl | rfl
        · exact jr.trans ry
        · exact ky
    · obtain ⟨p,q,pq,pm,qm,py,qy⟩ := exists_two_minima_below core (fun min => noIso y ⟨min,max⟩)
      obtain ⟨j,rfl⟩ := baseCases p pm (fun e => xy (e ▸ py))
      obtain ⟨k,rfl⟩ := baseCases q qm (fun e => xy (e ▸ qy))
      rcases allFinTwo (fun eq => pq (congrArg base eq)) i with rfl | rfl
      · exact py
      · exact qy
  exact ⟨⟨base,baseMin,baseSurvives,baseInjects,link.common,hubMax,hubSurvives,
    ⟨li,lib.le.trans link.left_lt_common.le⟩,unique,allTips⟩⟩

#print axioms incomparable_middles_in_contractible_strict_upper
#print axioms noBeat_weak_extremal_of_middle_le_two
#print axioms twoMiddleUpperLink_of_contractible
#print axioms TwoMiddleUpperLink.survivorGeometry

end FiniteTopology
