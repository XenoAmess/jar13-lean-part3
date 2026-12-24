module

public import FiniteTopologyR490PairGreedyTransport

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts

/-- Retain the common six lower positions and the specified two upper positions. -/
def pairEmbed (a b : Fin 6) (x : Fin 8) : Fin 12 :=
  if x.val < 6 then ⟨x.val, by have := x.isLt; omega⟩
  else if x.val = 6 then ⟨6+a.val, by have := a.isLt; omega⟩
  else ⟨6+b.val, by have := b.isLt; omega⟩

private theorem pairEmbed_injective (a b : Fin 6) (different : a ≠ b) :
    Function.Injective (pairEmbed a b) := by
  intro x y h
  have values := congrArg Fin.val h
  have diff : a.val ≠ b.val := fun same => different (Fin.ext same)
  have bx := x.isLt
  have by' := y.isLt
  apply Fin.ext
  simp only [pairEmbed] at values
  split_ifs at values <;> simp_all only [Fin.val_mk] <;> omega

private theorem bitAboveHead {col index : Nat} (bounded : col < 64) (high : 6 ≤ index) :
    col.testBit index = false := by
  apply Nat.testBit_lt_two_pow
  exact bounded.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) high)

private theorem getColumn_lt {columns : List Nat} (bounded : ∀ col ∈ columns, col < 64)
    (index : Nat) : (columns[index]?.getD 0) < 64 := by
  cases atIndex : columns[index]? with
  | none => decide
  | some col =>
    exact bounded col (List.mem_iff_getElem?.mpr ⟨index, atIndex⟩)

theorem pairGreedy_twelve_from_masks {base top : List Nat} (baseSize : base.length = 6)
    (bounded : ∀ col ∈ base ++ top, col < 64) (a b : Fin 6) (different : a ≠ b)
    (ord : StrictOrder 12 (rowsFromLower 12 (base ++ top))) :
    pairGreedy 8 (rowsFromLower 8 (base ++ [top[a.val]?.getD 0, top[b.val]?.getD 0]))
      (6 : Fin 8) (7 : Fin 8) =
    pairGreedy 12 (rowsFromLower 12 (base ++ top)) (pairEmbed a b 6) (pairEmbed a b 7) := by
  let left := top[a.val]?.getD 0
  let right := top[b.val]?.getD 0
  let small := base ++ [left,right]
  let full := base ++ top
  let f := pairEmbed a b
  change pairGreedy 8 (rowsFromLower 8 small) 6 7 =
    pairGreedy 12 (rowsFromLower 12 full) (f 6) (f 7)
  have column (y : Fin 8) : full[(f y).val]?.getD 0 = small[y.val]?.getD 0 := by
    have yBound := y.isLt
    by_cases low : y.val < 6
    · have low' : y.val < base.length := baseSize.symm ▸ low
      simp only [f, pairEmbed, if_pos low, full, small, List.getElem?_append_left low']
    · by_cases leftPoint : y.val = 6
      · have leftAt : base.length ≤ 6+a.val := by omega
        have localAt : base.length ≤ y.val := by omega
        simp [f, pairEmbed, low, leftPoint, full, small, left, List.getElem?_append_right leftAt,
          List.getElem?_append_right localAt, baseSize]
      · have rightPoint : y.val = 7 := by omega
        have rightAt : base.length ≤ 6+b.val := by omega
        have localAt : base.length ≤ y.val := by omega
        simp [f, pairEmbed, low, leftPoint, full, small, right, List.getElem?_append_right rightAt,
          List.getElem?_append_right localAt, baseSize, rightPoint]
  have edge (x y : Fin 8) :
      strict (rowsFromLower 12 full) (f x).val (f y).val =
        strict (rowsFromLower 8 small) x.val y.val := by
    rw [strict_rowsFromLower 12 full (f x) (f y), strict_rowsFromLower 8 small x y]
    have colBound := getColumn_lt bounded (f y).val
    by_cases low : x.val < 6
    · simpa only [f, pairEmbed, if_pos low] using
        congrArg (fun n : Nat => n.testBit x.val) (column y)
    · have high : 6 ≤ (f x).val := by
        simp only [f, pairEmbed, if_neg low]
        split <;> simp only [Fin.val_mk] <;> omega
      have smallBound : small[y.val]?.getD 0 < 64 := (column y) ▸ colBound
      rw [bitAboveHead colBound high, bitAboveHead smallBound (by omega)]
  have smallOrder : StrictOrder 8 (rowsFromLower 8 small) := by
    constructor
    · intro x
      exact (edge x x).symm.trans (ord.irrefl (f x))
    · intro x y z xy yz
      exact (edge x z).symm.trans
        (ord.trans (f x) (f y) (f z) ((edge x y).trans xy) ((edge y z).trans yz))
  apply pairGreedy_of_induced_ideal smallOrder ord f (pairEmbed_injective a b different) edge
  intro x inUnion
  change (x = f 6 ∨ strict (rowsFromLower 12 full) x.val (f 6).val = true) ∨
    (x = f 7 ∨ strict (rowsFromLower 12 full) x.val (f 7).val = true) at inUnion
  by_cases low : x.val < 6
  · let i : Fin 8 := ⟨x.val, by omega⟩
    exact ⟨i, Fin.ext (by simp [i, f, pairEmbed, low])⟩
  · have excludes (y : Fin 12) : strict (rowsFromLower 12 full) x.val y.val = false := by
      rw [strict_rowsFromLower 12 full x y]
      exact bitAboveHead (getColumn_lt bounded y.val) (by omega)
    rcases inUnion with (rfl | adjacent) | (rfl | adjacent)
    · exact ⟨6, rfl⟩
    · rw [excludes] at adjacent
      contradiction
    · exact ⟨7, rfl⟩
    · rw [excludes] at adjacent
      contradiction

theorem original_pairCheck_of_six_head_masks {base top : List Nat} (baseSize : base.length = 6)
    (bounded : ∀ col ∈ base ++ top, col < 64) (a b : Fin 6) (different : a ≠ b)
    (ord : StrictOrder 12 (rowsFromLower 12 (base ++ top)))
    (checked : pairGreedy 8 (rowsFromLower 8 (base ++ [top[a.val]?.getD 0, top[b.val]?.getD 0]))
      (6 : Fin 8) (7 : Fin 8) = true) :
    pairCheck 12 (rowsFromLower 12 (base ++ top)) = true := by
  let r := rowsFromLower 12 (base ++ top)
  let x := pairEmbed a b 6
  let y := pairEmbed a b 7
  have changed : pairGreedy 12 r x y = true :=
    (pairGreedy_twelve_from_masks baseSize bounded a b different ord).symm.trans checked
  have tip (p : Fin 12) (high : 6 ≤ p.val) : noSuccessor r p = true := by
    apply List.all_eq_true.mpr
    intro q _
    change (!strict r p.val q.val) = true
    rw [strict_rowsFromLower 12 (base ++ top) p q]
    simp only [bitAboveHead (getColumn_lt bounded q.val) high, Bool.not_false]
  have one : 6 ≤ x.val := by simp [x, pairEmbed]
  have two : 6 ≤ y.val := by simp [y, pairEmbed]
  have distinct : x ≠ y := fun same =>
    (by decide : (6 : Fin 8) ≠ 7) (pairEmbed_injective a b different same)
  apply List.any_eq_true.mpr
  refine ⟨x, by simp, Bool.and_eq_true_iff.mpr ⟨tip x one, ?_⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨y, by simp, Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr distinct, tip y two⟩, changed⟩⟩

#print axioms pairGreedy_twelve_from_masks
#print axioms original_pairCheck_of_six_head_masks

end FiniteTopology.R490FloorChecks
