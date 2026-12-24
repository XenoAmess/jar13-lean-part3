module

public import FiniteTopologyModernMarkedProfile
public import FiniteTopologyMarkedAtlasPredecessor
import all FiniteTopologyModernSharpDropProof
public import FiniteTopologyModernTwoMiddleDeepLink
import Batteries.Tactic.OpenPrivate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace FiniteTopology

open Set Topology ObstructionStructure
open private card_three_of_mem_distinct minima_card_ge_two not_isolated_of_connected
  nontrivial_strictLower_of_contractible noWeakPoint_of_noBeat_middle_unique
  ObstructionStructure.level_card_sum lowerSubtypeMap lowerSubtypeMap_openEmbedding
  categoricalOpen_image DiscreteMaxima.principal_lower_categorical
  deletedCard_add_one marked_deletion_equiv from FiniteTopologyModernSharpDropProof

universe u

theorem noWeakPoint_of_noBeat_two_minima_middle_le_three
    {P : Type u} [PartialOrder P] [Fintype P] (core : NoBeat P)
    (twoMin : (minima P).card = 2) (middleSmall : (middle P).card ≤ 3) :
    NoWeakPoint P := by
  classical
  have allMinBelow {p y : P} (minimal : IsMin p) (notMin : ¬ IsMin y) : p < y := by
    by_contra outside
    obtain ⟨i, j, different, im, jm, iy, jy⟩ := exists_two_minima_below core notMin
    have three := card_three_of_mem_distinct (mem_minima.mpr minimal)
      (mem_minima.mpr im) (mem_minima.mpr jm)
      (fun eq => outside (eq ▸ iy)) (fun eq => outside (eq ▸ jy)) different
    omega
  have exhaust {p q r : P} (pm : IsMiddle p) (qm : IsMiddle q) (rm : IsMiddle r)
      (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {z : P} (zm : IsMiddle z) :
      z = p ∨ z = q ∨ z = r := by
    by_contra! outside
    have sub : ({z,p,q,r} : Finset P) ⊆ middle P := by
      intro a mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact mem_middle.mpr zm
      · exact mem_middle.mpr pm
      · exact mem_middle.mpr qm
      · exact mem_middle.mpr rm
    have count := Finset.card_le_card sub
    rcases outside with ⟨zp,zq,zr⟩
    simp [zp,zq,zr,pq,pr,qr] at count
    omega
  have lowerOutside {y x : P} (below : y < x) : ∃ z : P, z < x ∧ ¬ z ≤ y := by
    by_contra! all
    exact (core x).2 ⟨y,below,all⟩
  have forcedMiddle {w y x : P} (wx : w < x) (wy : ¬ w ≤ y) (notMin : ¬ IsMin y) :
      IsMiddle w :=
    ⟨fun min => wy (allMinBelow min notMin).le, fun max => max.not_lt wx⟩
  intro x weak
  rcases weak with contractible | contractible
  · let L := {y : P // y < x}
    haveI : Nontrivial L := nontrivial_strictLower_of_contractible core contractible
    obtain ⟨u, beat | beat⟩ := exists_beat_of_contractible L contractible
    · obtain ⟨v, uv, least⟩ := beat
      have vm : IsMiddle v.val :=
        ⟨fun min => min.not_lt (show u.val < v.val from uv), fun max => max.not_lt v.property⟩
      obtain ⟨w, wx, wv⟩ := lowerOutside v.property
      have wm := forcedMiddle wx wv vm.1
      by_cases umin : IsMin u.val
      · let wL : L := ⟨w,wx⟩
        have vw : v.val < w := lt_of_le_of_ne (least wL (allMinBelow umin wm.1))
          (fun eq => wv eq.symm.le)
        obtain ⟨z, zw, zv⟩ := lowerOutside vw
        have zm := forcedMiddle zw zv vm.1
        have vz : v.val ≤ z := least ⟨z, zw.trans wx⟩ (allMinBelow umin zm.1)
        have distinct : v.val ≠ z := fun eq => zv eq.symm.le
        apply (core w).2
        refine ⟨z,zw,fun p pw => ?_⟩
        by_cases pmin : IsMin p
        · exact (allMinBelow pmin zm.1).le
        · rcases exhaust vm wm zm vw.ne distinct zw.ne.symm
            (show IsMiddle p from ⟨pmin, fun max => max.not_lt pw⟩) with eq | eq | eq
          · exact eq.symm ▸ vz
          · exact (pw.ne eq).elim
          · exact eq.le
      · have um : IsMiddle u.val := ⟨umin,fun max => max.not_lt (show u.val < v.val from uv)⟩
        obtain ⟨z, zv, zu⟩ := lowerOutside (show u.val < v.val from uv)
        have zm := forcedMiddle zv zu umin
        have uw : u.val ≠ w := fun eq => wv (eq ▸ (show u.val < v.val from uv).le)
        rcases exhaust um vm wm (show u.val < v.val from uv).ne uw
          (fun eq => wv eq.symm.le) zm with eq | eq | eq
        · exact zu eq.le
        · exact zv.ne eq
        · exact wv (eq.symm ▸ zv.le)
    · obtain ⟨v, vu, greatest⟩ := beat
      exact (core u.val).2 ⟨v.val,vu,fun p pu =>
        greatest ⟨p,pu.trans u.property⟩ pu⟩
  · let U := {y : P // x < y}
    let coreDual : NoBeat Pᵒᵈ := fun y => (core (OrderDual.ofDual y)).symm
    haveI : Nontrivial U := nontrivial_strictLower_of_contractible coreDual
      ((contractible_upperSet_orderDual_iff U).mpr contractible)
    obtain ⟨u, beat | beat⟩ := exists_beat_of_contractible U contractible
    · obtain ⟨v, uv, least⟩ := beat
      exact (core u.val).1 ⟨v.val,uv,fun p up =>
        least ⟨p,u.property.trans up⟩ up⟩
    · obtain ⟨v, vu, greatest⟩ := beat
      have xv : x < v.val := v.property
      have vm : IsMiddle v.val :=
        ⟨fun min => min.not_lt xv,fun max => max.not_lt (show v.val < u.val from vu)⟩
      obtain ⟨w, wu, wv⟩ := lowerOutside (show v.val < u.val from vu)
      have wm := forcedMiddle wu wv vm.1
      by_cases xmin : IsMin x
      · exact wv (greatest ⟨w,allMinBelow xmin wm.1⟩ wu)
      · have xm : IsMiddle x := ⟨xmin,fun max => max.not_lt xv⟩
        obtain ⟨z,zv,zx⟩ := lowerOutside xv
        have zm := forcedMiddle zv zx xmin
        have xw : x ≠ w := fun eq => wv (eq ▸ xv.le)
        rcases exhaust xm vm wm xv.ne xw (fun eq => wv eq.symm.le) zm with eq | eq | eq
        · exact zx eq.le
        · exact zv.ne eq
        · exact wv (eq.symm ▸ zv.le)

theorem ordinary_weak_noBeat_level_counts_add_five
    {P : Type u} [PartialOrder P] [Fintype P] [Nontrivial P] (core : NoBeat P)
    (base : P) (conn : ∀ y, (comparabilitySetoid P).r y base)
    {category : Nat} (size : Nat.card P ≤ category + 5)
    (cat : HasOrdinaryCategory (WithLowerSet P) category)
    {x : P} (weak : IsWeakPoint x) :
    (minima P).card = 3 ∧ (middle P).card = 2 ∧ (maxima P).card = category ∧
      Nat.card P = category + 5 := by
  classical
  have noIso := not_isolated_of_connected base conn
  have minGe := minima_card_ge_two core noIso
  have maxGe : category ≤ (maxima P).card := Nat.le_of_not_gt fun bad =>
    cat.2 _ bad (hasCategoricalOpenCover_maxima P)
  have sum := ObstructionStructure.level_card_sum noIso
  rw [← Nat.card_eq_fintype_card] at sum
  have middleGe : 2 ≤ (middle P).card := by
    by_contra! low
    exact noWeakPoint_of_noBeat_middle_unique core (fun y z ym zm =>
      Finset.card_le_one.mp (by omega : (middle P).card ≤ 1) y (mem_middle.mpr ym) z (mem_middle.mpr zm))
      x weak
  have minNotTwo : (minima P).card ≠ 2 := fun eq =>
    noWeakPoint_of_noBeat_two_minima_middle_le_three core eq (by omega) x weak
  omega

private theorem cover_add_maximum {P : Type u} [PartialOrder P] {a : P} (ha : IsMax a) {k : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {x : P // x ≠ a}) k) :
    HasCategoricalOpenCover (WithLowerSet P) (k + 1) := by
  let A : Set P := {x | x ≠ a}
  have lower : IsLowerSet A := by
    intro y x hxy hy hx
    exact hy ((ha.eq_of_le (hx ▸ hxy)).symm)
  obtain ⟨U, cat, all⟩ := cover
  let f := lowerSubtypeMap A
  let V : Fin (k + 1) → Set (WithLowerSet P) :=
    Fin.lastCases (Iic (WithLowerSet.toLowerSet a)) (fun i => f '' U i)
  refine ⟨V, fun i => ?_, fun x => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [V] using DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet a)
    · simpa [V] using categoricalOpen_image (lowerSubtypeMap_openEmbedding A lower) (cat j)
  · by_cases h : WithLowerSet.ofLowerSet x = a
    · exact ⟨Fin.last k, by simp [V, show x = WithLowerSet.toLowerSet a from h]⟩
    · let y : WithLowerSet A := WithLowerSet.toLowerSet ⟨WithLowerSet.ofLowerSet x, h⟩
      obtain ⟨i, hi⟩ := all y
      have image : f y = x := by
        change WithLowerSet.toLowerSet (WithLowerSet.ofLowerSet x) = x
        rfl
      exact ⟨i.castSucc, by simpa [V] using (show x ∈ f '' U i from ⟨y, hi, image⟩)⟩

private theorem allFinTwo {i j : Fin 2} (ij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem TwoMiddleSurvivorGeometry.maxima_sub_one_le {P : Type u} [PartialOrder P] [Fintype P]
    {x : P} (g : TwoMiddleSurvivorGeometry x)
    (xMin : IsMin x) (atLeast : 2 ≤ (maxima P).card)
    (noIso : ∀ y : P, ¬ (IsMin y ∧ IsMax y)) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    (maxima P).card - 1 ≤ b := by
  classical
  let S := (maxima P).erase g.hub
  have sCard : S.card = (maxima P).card - 1 :=
    Finset.card_erase_of_mem (mem_maxima.mpr g.hub_max)
  let index := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let first : Fin S.card := ⟨0,by omega⟩
  let Q := {y : P // y ≠ x}
  let lows (i : Fin 2) : Q := ⟨g.base i,g.base_survives i⟩
  let tips (j : S) : Q := ⟨j.val,fun eq =>
    noIso j.val ⟨eq.symm ▸ xMin,mem_maxima.mp (Finset.mem_erase.mp j.property).2⟩⟩
  let a : Fin 2 := Classical.choose g.hub_supported
  have aBelow : g.base a ≤ g.hub := Classical.choose_spec g.hub_supported
  have hub_unique (missing : ¬ ∀ i, g.base i ≤ g.hub) (j : Fin 2)
      (below : g.base j ≤ g.hub) : j = a := by
    by_contra different
    exact missing (fun i => (allFinTwo different i).elim
      (fun eq => eq.symm ▸ below) (fun eq => eq.symm ▸ aBelow))
  let lower (y : Q) (notmax : ¬ IsMax y.val) : Fin 2 :=
    Classical.choose (g.lower_unique y.val y.property notmax)
  have lowerOK (y : Q) (h : ¬ IsMax y.val) :
      g.base (lower y h) ≤ y.val ∧ ∀ i, g.base i ≤ y.val → i = lower y h :=
    Classical.choose_spec (g.lower_unique y.val y.property h)
  let hubCode : BipartiteTwoOrder S.card :=
    if ∀ i, g.base i ≤ g.hub then DiscreteMaxima.apex first else DiscreteMaxima.base a
  let phi (y : Q) : BipartiteTwoOrder S.card :=
    if max : IsMax y.val then
      if same : y.val = g.hub then hubCode
      else DiscreteMaxima.apex (index ⟨y.val,Finset.mem_erase.mpr ⟨same,mem_maxima.mpr max⟩⟩)
    else DiscreteMaxima.base (lower y max)
  have monotone {y z : Q} (le : y ≤ z) : phi y ≤ phi z := by
    rcases lt_or_eq_of_le le with strict | eq
    swap
    · rw [eq]
    have strict' : y.val < z.val := strict
    have notMaxY : ¬ IsMax y.val := fun m => m.not_lt strict'
    rw [show phi y = DiscreteMaxima.base (lower y notMaxY) from dif_neg notMaxY]
    by_cases maxZ : IsMax z.val
    · rw [show phi z = _ from dif_pos maxZ]
      by_cases hz : z.val = g.hub
      · rw [dif_pos hz]
        by_cases both : ∀ i, g.base i ≤ g.hub
        · rw [show hubCode = DiscreteMaxima.apex first from if_pos both]
          exact trivial
        · rw [show hubCode = DiscreteMaxima.base a from if_neg both]
          have label : lower y notMaxY = a := hub_unique both _ (hz ▸ (lowerOK y notMaxY).1.trans le)
          rw [label]
          exact le_rfl
      · rw [dif_neg hz]
        exact trivial
    · rw [show phi z = DiscreteMaxima.base (lower z maxZ) from dif_neg maxZ]
      have label := (lowerOK z maxZ).2 _ ((lowerOK y notMaxY).1.trans le)
      rw [label]
      exact le_rfl
  let q : Q →o BipartiteTwoOrder S.card := ⟨phi,fun _ _ h => monotone h⟩
  have baseOK (i : Fin 2) : q (lows i) = DiscreteMaxima.base i := by
    have notmax : ¬ IsMax (lows i).val := fun m => noIso _ ⟨g.base_min i,m⟩
    change phi (lows i) = _
    rw [show phi (lows i) = DiscreteMaxima.base (lower (lows i) notmax) from dif_neg notmax]
    rw [← (lowerOK (lows i) notmax).2 i le_rfl]
  have topOK (j : S) : q (tips j) = DiscreteMaxima.apex (index j) := by
    have max : IsMax (tips j).val := mem_maxima.mp (Finset.mem_erase.mp j.property).2
    have diff : (tips j).val ≠ g.hub := (Finset.mem_erase.mp j.property).1
    change phi (tips j) = _
    rw [show phi (tips j) = _ from dif_pos max, dif_neg diff]
  let all : Finset (Fin S.card) := Finset.univ
  have rect := card_le_categoricalOpenCover_of_common_bipartiteTwo_rectangle q lows baseOK
    all (fun j => tips (index.symm j.val))
    (fun j => (topOK (index.symm j.val)).trans (congrArg DiscreteMaxima.apex (index.apply_symm_apply j.val)))
    (fun i j => (g.tips_all _ (mem_maxima.mp (Finset.mem_erase.mp (index.symm j.val).property).2)
      (Finset.mem_erase.mp (index.symm j.val).property).1 i).le) cover
  simpa [all,sCard] using rect

theorem ordinary_le_target_succ_of_noBeat_weak_add_five
    {P : Type u} [PartialOrder P] [Fintype P] [Nontrivial P]
    (core : NoBeat P) {x : P} (conn : ∀ y, (comparabilitySetoid P).r y x)
    {a b : Nat} (two : 2 ≤ a) (size : Nat.card P ≤ a+5)
    (before : HasOrdinaryCategory (WithLowerSet P) a) (point : IsWeakPoint x)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ b+1 := by
  classical
  obtain ⟨mins,mids,maxs,_⟩ := ordinary_weak_noBeat_level_counts_add_five core x conn size before point
  by_cases xMax : IsMax x
  · exact Nat.le_of_not_gt (fun small => before.2 _ small (cover_add_maximum xMax after))
  have xMin : IsMin x :=
    (noBeat_weak_extremal_of_middle_le_two core mids.le point).resolve_right xMax
  have contractible : ContractibleSpace (WithUpperSet {y : P // x < y}) := by
    rcases point with lower | upper
    · letI := lower
      obtain ⟨p⟩ : Nonempty (WithUpperSet {y : P // y < x}) := inferInstance
      exact (xMin.not_lt p.ofUpperSet.property).elim
    · exact upper
  obtain ⟨link⟩ := twoMiddleUpperLink_of_contractible core mids.le contractible
  have noIso := not_isolated_of_connected x conn
  obtain ⟨geometry⟩ := link.survivorGeometry core xMin mins noIso
  have bound := geometry.maxima_sub_one_le xMin (maxs.symm ▸ two) noIso after
  omega

theorem no_ordinarySeven_toThree_throughTwelve_of_noBeat
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (small : Nat.card P ≤ 12) (connected : orderComponentCount P = 1)
    (core : NoBeat P) (weak : IsWeakPoint x)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (afterCover : HasCategoricalOpenCover (WithLowerSet {z : P // z ≠ x}) 3) : False := by
  obtain ⟨survives⟩ : Nonempty {z : P // z ≠ x} := nonempty_delete_weakPoint x weak
  letI : Nontrivial P := ⟨⟨survives.val, x, survives.property⟩⟩
  letI := Fintype.ofFinite P
  have h := ordinary_le_target_succ_of_noBeat_weak_add_five core
    ((orderComponentCount_eq_one_iff_connected x).mp connected)
    (by decide : 2 ≤ 7) small before weak afterCover
  omega

#print axioms no_ordinarySeven_toThree_throughTwelve_of_noBeat

namespace MarkedOrder

theorem twelve_seven_three_parent_of_beat_dominated_by_mark
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 12) (profile : HasAtlasProfile M 7 1 3 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    ∃ y : M.Point, ∃ away : M.mark ≠ y,
      BeatDominatedBy y M.mark ∧ Nat.card (erase M y away).Point = 11 ∧
      orderComponentCount (erase M y away).Point = 1 ∧
      HasOrdinaryCategory (WithLowerSet (erase M y away).Point) 7 := by
  classical
  obtain ⟨_, _, connected, profiles⟩ := profile
  obtain ⟨weak, before, after⟩ := profiles.holds
  have nonBeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
    intro beat
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    exact before.1.2 3 (by decide) (after.1.1.of_homotopyEquiv e)
  have beatExists : ∃ y : M.Point, UpBeat y ∨ DownBeat y := by
    by_contra absence
    have clean : NoBeat M.Point := fun y => not_or.mp (fun beat => absence ⟨y,beat⟩)
    exact no_ordinarySeven_toThree_throughTwelve_of_noBeat size.le connected clean weak before.1 after.1.1
  obtain ⟨y, beat⟩ := beatExists
  have away : y ≠ M.mark := fun eq => nonBeat (eq ▸ beat)
  obtain ⟨d, witness⟩ : ∃ d : M.Point, BeatDominatedBy y d := by
    rcases beat with ⟨d, yd, least⟩ | ⟨d, dy, greatest⟩
    · exact ⟨d, Or.inl ⟨yd,least⟩⟩
    · exact ⟨d, Or.inr ⟨dy,greatest⟩⟩
  have marked : d = M.mark := by
    by_contra diff
    exact (noSameColorBeat_mark_iff M.mark).mp irreducible y d away diff witness
  have parentSize := deletedCard_add_one y
  have inner : Nat.card {z : M.Point // z ≠ y} = 11 := by omega
  have parentOrdinary := ((orderCategoryDepthAt_iff_of_beatDeletion beat).mp before).1
  have parentConnected :=
    (orderComponentCount_beatFold beat).symm.trans connected
  exact ⟨y, away.symm, marked ▸ witness, inner, parentConnected, parentOrdinary⟩

private theorem no_eleven_predecessor (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 11) : ¬ HasAtlasProfile M 7 1 3 1 := by
  intro profile
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨_, _, connected, endpoints⟩ := profile
  obtain ⟨weak, before, after⟩ := endpoints.holds
  obtain ⟨labels, atMark⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical weak M.mark
    ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
    (by decide : 2 ≤ 7) (by decide : 3 < 7) before.1 after.1 (by omega)
  let sizes := sharpTwoBlockSizes 7 3
  have atLargest : sizes (1 : Fin 2) = 4 := by decide +kernel
  have bounds : ∀ i, sizes i ≤ 4 := by
    intro i
    fin_cases i <;> decide +kernel
  have five := WeakTwoIncidenceBlock.target_ordinary sizes (1 : Fin 2) atLargest bounds
  have three := after.1.of_homeomorph (lowerSetHomeomorph (marked_deletion_equiv labels atMark))
  exact (by decide : (3 : Nat) ≠ 5) (three.unique five)

theorem twelve_seven_three_source_irreducible (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (profile : HasAtlasProfile M 7 1 3 1) :
    NoSameColorBeat (fun y : M.Point => y = M.mark) :=
  atlas_irreducible_of_missing_predecessor no_eleven_predecessor M size profile

#print axioms twelve_seven_three_parent_of_beat_dominated_by_mark
#print axioms twelve_seven_three_source_irreducible

end MarkedOrder

end FiniteTopology
