module

public import FiniteTopologyModernSevenSameBeatFreeFrame
public import FiniteTopologyEnumerate

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenSameMinimal

open Topology ObstructionStructure
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

private theorem sort_finite {P : Type*} {n : Nat} (f : P → Nat) (initial : Fin n ≃ P) :
    ∃ e : Fin n ≃ P, Monotone (f ∘ e) := by
  let le (i j : Fin n) := decide (f (initial i) ≤ f (initial j))
  let sorted := (List.finRange n).mergeSort le
  have perm : sorted.Perm (List.finRange n) := List.mergeSort_perm _ _
  have len : sorted.length = n := perm.length_eq.trans List.length_finRange
  let get (i : Fin n) : Fin n := sorted.get (Fin.cast len.symm i)
  have inject : Function.Injective get := by
    intro i j eq
    have nd := perm.nodup_iff.mpr (List.nodup_finRange n)
    have hj := nd.get_inj_iff.mp eq
    exact Fin.ext (congrArg (fun z : Fin sorted.length => z.val) hj)
  have surj : Function.Surjective get := Finite.surjective_of_injective inject
  let reindex := Equiv.ofBijective get ⟨inject,surj⟩
  refine ⟨reindex.trans initial,?_⟩
  have trans (i j k : Fin n) (ij : le i j = true) (jk : le j k = true) : le i k = true := by
    change decide (f (initial i) ≤ f (initial k)) = true
    exact decide_eq_true ((of_decide_eq_true ij : f (initial i) ≤ f (initial j)).trans (of_decide_eq_true jk))
  have total (i j : Fin n) : (le i j || le j i) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have sorted_ok : List.Pairwise (fun i j => le i j = true) sorted :=
    List.pairwise_mergeSort (le := le) trans total (List.finRange n)
  intro i j leIJ
  rcases lt_or_eq_of_le leIJ with lt | rfl
  · have item := List.pairwise_iff_get.mp sorted_ok (Fin.cast len.symm i)
      (Fin.cast len.symm j) (show (Fin.cast len.symm i) < (Fin.cast len.symm j) from lt)
    exact of_decide_eq_true item
  · exact le_rfl

def peakMasks : List Nat := [3,2055,2059]

def fullColumns (a b : Fin 2) (tail : Rows) : Rows :=
  [0,0,2048 + 2 ^ a.val,2048 + 2 ^ b.val,2063] ++ tail ++ [0]

def fullRows (a b : Fin 2) (tail : Rows) : Rows := transposeRows (fullColumns a b tail)

private abbrev Slot := Fin 5 ⊕ (Fin 6 ⊕ Fin 1)

private def coord : Slot ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl (Fin 5)) (finSumFinEquiv : Fin 6 ⊕ Fin 1 ≃ Fin 7)).trans
    (finSumFinEquiv : Fin 5 ⊕ Fin 7 ≃ Fin 12)

private theorem head_coord (i : Fin 5) : (coord (.inl i)).val = i.val := rfl
private theorem peak_coord (i : Fin 6) : (coord (.inr (.inl i))).val = 5 + i.val := rfl

private def headMask (a b : Fin 2) (j : Fin 5) : Nat :=
  ![0,0,2048 + 2 ^ a.val,2048 + 2 ^ b.val,2063] j

private abbrev headCode (a b : Fin 2) (i j : Fin 5) : Prop :=
  (i.val = a.val ∧ j = 2) ∨ (i.val = b.val ∧ j = 3) ∨ (i.val < 4 ∧ j = 4)

private theorem head_bit : ∀ (a b : Fin 2) (i j : Fin 5),
    (headMask a b j).testBit (coord (.inl i)) = true ↔ headCode a b i j := by decide +kernel

private theorem head_mark_bit : ∀ (a b : Fin 2) (j : Fin 5),
    (headMask a b j).testBit (coord (.inr (.inr 0))) = true ↔ j = 2 ∨ j = 3 ∨ j = 4 := by
  decide +kernel

private theorem head_peak_bit : ∀ (a b : Fin 2) (i : Fin 6) (j : Fin 5),
    (headMask a b j).testBit (coord (.inr (.inl i))) = false := by decide +kernel

private def sideMask (left right : Bool) : Nat := if left then 2055 else if right then 2059 else 3

private theorem side_head_bit :
    ∀ (left right : Bool) (i : Fin 5), ¬ (left = true ∧ right = true) →
      ((sideMask left right).testBit (coord (.inl i)) = true ↔
        i.val < 2 ∨ (i = 2 ∧ left = true) ∨ (i = 3 ∧ right = true)) := by decide +kernel

private theorem side_mark_bit :
    ∀ left right : Bool,
      (sideMask left right).testBit (coord (.inr (.inr 0))) = true ↔ left = true ∨ right = true := by
  decide +kernel

private theorem side_peak_bit :
    ∀ (left right : Bool) (i : Fin 6),
      (sideMask left right).testBit (coord (.inr (.inl i))) = false := by decide +kernel

private theorem side_allowed : ∀ left right : Bool, sideMask left right ∈ peakMasks := by decide +kernel

private def head {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (i : Fin 5) : P :=
  ![frame.base 0, frame.base 1, frame.link.left, frame.link.right, frame.link.common] i

private lemma head_left_right_ne {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) : frame.link.left ≠ frame.link.right :=
  fun e => frame.link.off_left e.le

private theorem head_injective {P : Type} [PartialOrder P] {x : P} [Nontrivial P]
    (frame : TwelveSevenMinimalFrame P x)
    (hubNotMin : ¬ IsMin frame.link.common) : Function.Injective (head frame) := by
  have bne : frame.base 0 ≠ frame.base 1 := frame.base_inj.ne (by decide)
  have lb (i : Fin 2) : frame.base i ≠ frame.link.left :=
    fun e => frame.link.left_middle.1 (e ▸ frame.base_min i)
  have rb (i : Fin 2) : frame.base i ≠ frame.link.right :=
    fun e => frame.link.right_middle.1 (e ▸ frame.base_min i)
  have hb (i : Fin 2) : frame.base i ≠ frame.link.common :=
    fun e => hubNotMin (e ▸ frame.base_min i)
  have lr := head_left_right_ne frame
  have lh := frame.link.left_lt_common.ne
  have rh := frame.link.right_lt_common.ne
  intro i j eq
  fin_cases i <;> fin_cases j <;>
    simp_all [head, bne, bne.symm, lb, (lb _).symm, rb, (rb _).symm,
      hb, (hb _).symm, lr, lr.symm, lh, lh.symm, rh, rh.symm]

private theorem head_compare {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (sees : ∀ i, frame.base i < frame.link.common)
    (a b : Fin 2)
    (left : ∀ i, frame.base i < frame.link.left ↔ i = a)
    (right : ∀ i, frame.base i < frame.link.right ↔ i = b)
    (i j : Fin 5) : headCode a b i j ↔ head frame i < head frame j := by
  have ol : ¬ frame.link.left < frame.link.right := fun e => frame.link.off_left e.le
  have oright : ¬ frame.link.right < frame.link.left := fun e => frame.link.off_right e.le
  have low (i : Fin 2) (p : P) : ¬ p < frame.base i := (frame.base_min i).not_lt
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [headCode,head,low,frame.hub_max.not_lt,ol,oright,
      frame.link.left_lt_common,frame.link.right_lt_common,sees,left,right]

private theorem mark_head_compare {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (i : Fin 5) :
    (i = 2 ∨ i = 3 ∨ i = 4) ↔ x < head frame i := by
  have low (i : Fin 2) : ¬ x < frame.base i := (frame.base_min i).not_lt
  fin_cases i <;> simp [head,low,frame.link.x_lt_left,frame.link.x_lt_right,
    frame.link.x_lt_left.trans frame.link.left_lt_common]

private theorem peak_compare {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (y : P) (peak : IsMax y)
    (notHub : y ≠ frame.link.common) (i : Fin 5) :
    (i.val < 2 ∨ (i = 2 ∧ frame.link.left < y) ∨ (i = 3 ∧ frame.link.right < y)) ↔
      head frame i < y := by
  fin_cases i <;> simp [head,frame.exterior_above_bases y peak notHub,frame.hub_max.not_lt]

private theorem mark_peak_compare {P : Type} [PartialOrder P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (y : P) (peak : IsMax y) :
    (frame.link.left < y ∨ frame.link.right < y) ↔ x < y := by
  refine ⟨fun h => h.elim (frame.link.x_lt_left.trans ·) (frame.link.x_lt_right.trans ·),fun xy => ?_⟩
  rcases frame.link.covers y xy with h | h
  · exact .inl (lt_of_le_of_ne h (fun e => frame.link.left_middle.2 (e.symm ▸ peak)))
  · exact .inr (lt_of_le_of_ne h (fun e => frame.link.right_middle.2 (e.symm ▸ peak)))

set_option maxHeartbeats 2500000 in
theorem actual_coordinates {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (size : Nat.card P = 12) (connected : orderComponentCount P = 1)
    (sevenMax : (maxima P).card = 7) (minimal : IsMin x) (noBeat : NoBeat P)
    (frame : TwelveSevenMinimalFrame P x) (sees : ∀ i, frame.base i < frame.link.common) :
    ∃ (a b : Fin 2) (tail : Rows), tail ∈ maskMultisets peakMasks 6 0 ∧ 2055 ∈ tail ∧ 2059 ∈ tail ∧
      ∃ ord : StrictOrder 12 (fullRows a b tail),
        ∃ iso : CategoryOrder ord ≃o P, iso (Fin.last 11) = x := by
  classical
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := nontrivial_connected_no_isolated x ((orderComponentCount_eq_one_iff_connected x).mp connected)
  obtain ⟨a,aBelow,aUnique⟩ := frame.left_base
  obtain ⟨b,bBelow,bUnique⟩ := frame.right_base
  have leftBase (i : Fin 2) : frame.base i < frame.link.left ↔ i = a :=
    ⟨fun low => aUnique i low,fun e => e.symm ▸ aBelow⟩
  have rightBase (i : Fin 2) : frame.base i < frame.link.right ↔ i = b :=
    ⟨fun low => bUnique i low,fun e => e.symm ▸ bBelow⟩
  let outside := (maxima P).erase frame.link.common
  have six : outside.card = 6 := by
    change ((maxima P).erase frame.link.common).card = 6
    rw [Finset.card_erase_of_mem (mem_maxima.mpr frame.hub_max),sevenMax]
  let side (y : P) : Nat := sideMask (decide (frame.link.left < y)) (decide (frame.link.right < y))
  let start : (outside : Type) ≃ Fin 6 := Fintype.equivFinOfCardEq ((Fintype.card_coe outside).trans six)
  obtain ⟨perm,sorted⟩ := sort_finite (fun j : Fin 6 => side (start.symm j).val) (Equiv.refl (Fin 6))
  let ends : Fin 6 ≃ (outside : Type) := perm.trans start.symm
  let peak (i : Fin 6) : P := (ends i).val
  have peakAt (i : Fin 6) : peak i ≠ frame.link.common ∧ IsMax (peak i) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (ends i).property
    exact ⟨ne,mem_maxima.mp mem⟩
  have peakInj : Function.Injective peak := fun _ _ eq => ends.injective (Subtype.ext eq)
  have markNotMax : ¬ IsMax x := fun top => top.not_lt frame.link.x_lt_left
  have hubNotMin : ¬ IsMin frame.link.common := fun low => low.not_lt frame.link.left_lt_common
  have headInj := head_injective frame hubNotMin
  have headNotMark (i : Fin 5) : head frame i ≠ x := by
    fin_cases i
    · exact frame.base_ne_mark 0
    · exact frame.base_ne_mark 1
    · exact frame.link.x_lt_left.ne.symm
    · exact frame.link.x_lt_right.ne.symm
    · exact (frame.link.x_lt_left.trans frame.link.left_lt_common).ne.symm
  have headNotExterior (i : Fin 5) (j : Fin 6) : head frame i ≠ peak j := by
    fin_cases i
    · intro e
      exact noIsolated _ ⟨e ▸ frame.base_min 0,(peakAt j).2⟩
    · intro e
      exact noIsolated _ ⟨e ▸ frame.base_min 1,(peakAt j).2⟩
    · intro e
      change frame.link.left = peak j at e
      exact frame.link.left_middle.2 (e.symm ▸ (peakAt j).2)
    · intro e
      change frame.link.right = peak j at e
      exact frame.link.right_middle.2 (e.symm ▸ (peakAt j).2)
    · exact (peakAt j).1.symm
  have exteriorNotMark (i : Fin 6) : peak i ≠ x := fun e => markNotMax (e ▸ (peakAt i).2)
  let label : Slot → P := Sum.elim (head frame) (Sum.elim peak (fun _ => x))
  have inj : Function.Injective label := by
    rintro (i|(i|i)) (j|(j|j)) equal
    · exact congrArg Sum.inl (headInj equal)
    · exact (headNotExterior i j equal).elim
    · exact (headNotMark i equal).elim
    · exact (headNotExterior j i equal.symm).elim
    · exact congrArg (fun i : Fin 6 => (Sum.inr (Sum.inl i) : Slot)) (peakInj equal)
    · exact (exteriorNotMark i equal).elim
    · exact (headNotMark j equal.symm).elim
    · exact (exteriorNotMark j equal.symm).elim
    · exact congrArg (fun i : Fin 1 => (Sum.inr (Sum.inr i) : Slot)) (Subsingleton.elim _ _)
  have count : Fintype.card Slot = Fintype.card P := by
    rw [← Nat.card_eq_fintype_card (α := P),size]
    simp [Slot]
  let e := coord.symm.trans (Equiv.ofBijective label
    ((Fintype.bijective_iff_injective_and_card label).mpr ⟨inj,count⟩))
  have labelAt (i : Slot) : e (coord i) = label i := congrArg label (coord.symm_apply_apply i)
  let masks (i : Fin 6) := side (peak i)
  let tail := List.ofFn masks
  have mono : Monotone masks := by
    change Monotone ((fun j : Fin 6 => side (start.symm j).val) ∘ perm)
    exact sorted
  have legal : tail ∈ maskMultisets peakMasks 6 0 := by
    apply mem_maskMultisets_iff.mpr
    refine ⟨by simp [tail],?_,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ordered
      have iBound : i < 6 := by simpa [tail] using hi
      have jBound : j < 6 := by simpa [tail] using hj
      simpa only [tail,List.getElem_ofFn] using (mono (show (⟨i,iBound⟩ : Fin 6) ≤ ⟨j,jBound⟩ from ordered.le))
    · intro m hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨side_allowed _ _,Nat.zero_le _⟩
  have different_sides (i : Fin 6) :
      ¬ (decide (frame.link.left < peak i) = true ∧ decide (frame.link.right < peak i) = true) := by
    rintro ⟨hl,hr⟩
    exact (peakAt i).1 (frame.link.common_unique _ (of_decide_eq_true hl) (of_decide_eq_true hr))
  have extra_peak (v : P) (middle : IsMiddle v) :
      ∃ i, v < peak i := by
    obtain ⟨u,w,different,topU,topW,vu,vw⟩ := exists_two_maxima_above noBeat middle.2
    have lift (z : P) (top : IsMax z) (other : z ≠ frame.link.common) (above : v < z) :
        ∃ i, v < peak i := by
      let fin : outside := ⟨z,Finset.mem_erase.mpr ⟨other,mem_maxima.mpr top⟩⟩
      obtain ⟨i,hi⟩ := ends.surjective fin
      exact ⟨i,by simpa only [peak,hi] using above⟩
    by_cases hub : u = frame.link.common
    · exact lift w topW (fun equal => different (hub.trans equal.symm)) vw
    · exact lift u topU hub vu
  obtain ⟨l,lAbove⟩ := extra_peak frame.link.left frame.link.left_middle
  obtain ⟨r,rAbove⟩ := extra_peak frame.link.right frame.link.right_middle
  have otherLeft : ¬ frame.link.left < peak r :=
    fun above => (peakAt r).1 (frame.link.common_unique _ above rAbove)
  have leftSeen : 2055 ∈ tail := by
    apply List.mem_ofFn.mpr
    exact ⟨l,by simp [masks,side,sideMask,lAbove]⟩
  have rightSeen : 2059 ∈ tail := by
    apply List.mem_ofFn.mpr
    exact ⟨r,by simp [masks,side,sideMask,otherLeft,rAbove]⟩
  let columns := fullColumns a b tail
  let raw := fullRows a b tail
  have tailSize : tail.length = 6 := by simp [tail]
  have width : columns.length = 12 := by simp [columns,fullColumns,tailSize]
  have atHead (j : Fin 5) : row columns (coord (.inl j)) = headMask a b j := by
    fin_cases j <;> rfl
  have atMark : row columns (coord (.inr (.inr 0))) = 0 := by
    change (([0,0,2048 + 2 ^ a.val,2048 + 2 ^ b.val,2063] ++ tail) ++ [0])[11]?.getD 0 = 0
    rw [List.getElem?_append_right (by simp [tailSize])]
    simp [tailSize]
  have atPeak (j : Fin 6) : row columns (coord (.inr (.inl j))) = masks j := by
    rw [peak_coord]
    change (([0,0,2048 + 2 ^ a.val,2048 + 2 ^ b.val,2063] ++ tail) ++ [0])[5+j.val]?.getD 0 = masks j
    rw [List.getElem?_append_left (by simp [tailSize]; omega)]
    rw [List.getElem?_append_right (by change 5 ≤ 5+j.val; omega)]
    change tail[5+j.val-5]?.getD 0 = masks j
    rw [show 5+j.val-5 = j.val by omega]
    simp only [tail,List.getElem?_ofFn,j.isLt,dif_pos,Option.getD_some]
  have cmp_slots (i j : Slot) : strict raw (coord i) (coord j) = true ↔ e (coord i) < e (coord j) := by
    rw [labelAt i,labelAt j]
    change strict (transposeRows columns) (coord i) (coord j) = true ↔ label i < label j
    rw [strict_transpose (by rw [width]; exact (coord i).isLt)]
    change (row columns (coord j)).testBit (coord i) = true ↔ label i < label j
    rcases j with j | (j | j)
    · rw [atHead j]
      rcases i with i | (i | i)
      · exact (head_bit a b i j).trans (head_compare frame sees a b leftBase rightBase i j)
      · rw [head_peak_bit]; simp [label,(peakAt i).2.not_lt]
      · have eq : i = 0 := Subsingleton.elim _ _
        subst i
        exact (head_mark_bit a b j).trans (mark_head_compare frame j)
    · rw [atPeak j]
      rcases i with i | (i | i)
      · change (sideMask _ _).testBit _ = true ↔ head frame i < peak j
        rw [side_head_bit _ _ i (different_sides j)]
        simpa using peak_compare frame (peak j) (peakAt j).2 (peakAt j).1 i
      · change (sideMask _ _).testBit _ = true ↔ peak i < peak j
        rw [side_peak_bit]; simp [(peakAt i).2.not_lt]
      · have eq : i = 0 := Subsingleton.elim _ _
        subst i
        change (sideMask _ _).testBit _ = true ↔ x < peak j
        rw [side_mark_bit]
        simpa using mark_peak_compare frame (peak j) (peakAt j).2
    · have eq : j = 0 := Subsingleton.elim _ _
      subst j
      rw [atMark]
      simp [label,minimal.not_lt]
  have cmp (i j : Fin 12) : strict raw i j = true ↔ e i < e j := by
    obtain ⟨i,rfl⟩ := coord.surjective i
    obtain ⟨j,rfl⟩ := coord.surjective j
    exact cmp_slots i j
  let ord : StrictOrder 12 raw :=
    ⟨fun i => Bool.eq_false_iff.mpr fun cycle => lt_irrefl _ ((cmp i i).mp cycle),
      fun i j k ij jk => (cmp i k).mpr (((cmp i j).mp ij).trans ((cmp j k).mp jk))⟩
  let iso : CategoryOrder ord ≃o P := ⟨e,fun {i j} => by
    let ii : Fin 12 := i
    let jj : Fin 12 := j
    change e ii ≤ e jj ↔ ii = jj ∨ strict raw ii jj = true
    exact le_iff_eq_or_lt.trans ((e.apply_eq_iff_eq).or (cmp ii jj).symm)⟩
  exact ⟨a,b,tail,legal,leftSeen,rightSeen,ord,iso,labelAt (.inr (.inr 0))⟩

#print axioms actual_coordinates

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenSameMinimal
