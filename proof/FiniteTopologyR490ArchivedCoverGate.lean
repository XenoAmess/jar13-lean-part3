module

public import FiniteTopologyR490FloorMaxima
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open WeakDeletionLevelLayouts WeakDeletionMaskedBeat ObstructionStructure

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- The strict predecessors of a column with no selected point above them. -/
def immediatePredecessors (base : List Nat) (column : Nat) : Nat :=
  extensionMask (fun i =>
    column.testBit i && !((List.finRange base.length).any fun z =>
      column.testBit z.val && (base[z.val]?.getD 0).testBit i)) base.length

private def UpperCover {P : Type*} [PartialOrder P] (x y : P) : Prop :=
  x < y ∧ ∀ z, x < z → ¬ z < y

private theorem exists_two_covers {P : Type*} [PartialOrder P] [Finite P]
    (x : P) (above : ∃ y, x < y) (notBeat : ¬ UpBeat x) :
    ∃ u v, u ≠ v ∧ UpperCover x u ∧ UpperCover x v := by
  classical
  have choose (y : P) (xy : x < y) : ∃ u ≤ y, UpperCover x u := by
    let s : Set P := {u | x < u ∧ u ≤ y}
    obtain ⟨u, minimal⟩ := Set.Finite.exists_minimal (Set.toFinite s) ⟨y, xy, le_rfl⟩
    have hu : x < u ∧ u ≤ y := minimal.prop
    refine ⟨u, hu.2, hu.1, fun z xz zu => ?_⟩
    have same : u = z := minimal.eq_of_ge ⟨xz, zu.le.trans hu.2⟩ zu.le
    exact zu.ne same.symm
  obtain ⟨y, hy⟩ := above
  obtain ⟨u, _, hu⟩ := choose y hy
  have counter : ∃ q, x < q ∧ ¬ u ≤ q := by
    by_contra notCounter
    push_neg at notCounter
    exact notBeat ⟨u, hu.1, notCounter⟩
  obtain ⟨q, hq, qNot⟩ := counter
  obtain ⟨v, vq, hv⟩ := choose q hq
  exact ⟨u, v, fun e => qNot (e ▸ vq), hu, hv⟩

private theorem immediate_sound {n : Nat} {base columns : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ columns)))
    (heads : base.length ≤ n)
    (i j : CategoryOrder ord) (bottom : i.val < base.length)
    (cov : UpperCover i j) :
    (immediatePredecessors base ((base ++ columns)[j.val]?.getD 0)).testBit i.val = true := by
  have row : ((base ++ columns)[j.val]?.getD 0).testBit i.val = true := by
    rw [← strict_rowsFromLower n (base ++ columns) i j]
    exact cov.1
  simp only [immediatePredecessors, testBit_extensionMask, bottom, decide_true, Bool.true_and,
    row, Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro existsIntermediate
  obtain ⟨z, hz, witness⟩ := List.any_eq_true.mp existsIntermediate
  obtain ⟨right, left⟩ := Bool.and_eq_true_iff.mp witness
  let z' : CategoryOrder ord := ⟨z.val, z.isLt.trans_le heads⟩
  have iz : i < z' := by
    change strict (rowsFromLower n (base ++ columns)) i.val z'.val = true
    rw [strict_rowsFromLower n (base ++ columns) i z']
    simpa only [z', List.getElem?_append_left z.isLt] using left
  have zj : z' < j := by
    change strict (rowsFromLower n (base ++ columns)) z'.val j.val = true
    rw [strict_rowsFromLower n (base ++ columns) z' j]
    exact right
  exact cov.2 z' iz zj

private theorem col_lt_of_bounded {base columns : List Nat}
    (bounded : ∀ col ∈ base ++ columns, col < 2 ^ base.length) (i : Nat) :
    ((base ++ columns)[i]?.getD 0) < 2 ^ base.length := by
  cases eq : (base ++ columns)[i]? with
  | none => simp [eq, Nat.two_pow_pos]
  | some col =>
    obtain ⟨valid, atIndex⟩ := List.getElem?_eq_some_iff.mp eq
    simpa [eq] using bounded col (atIndex ▸ List.getElem_mem valid)

private theorem bottom_not_max {n : Nat} {base columns : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ columns)))
    (bounded : ∀ col ∈ base ++ columns, col < 2 ^ base.length)
    (maximaCount : maxCount n (rowsFromLower n (base ++ columns)) = n - base.length)
    (i : CategoryOrder ord) (low : i.val < base.length) : ¬ IsMax i := by
  classical
  intro isMax
  let cap (j : Fin (n - base.length)) : CategoryOrder ord := ⟨base.length + j.val, by
    have := j.isLt
    omega⟩
  have capMax (j : Fin (n - base.length)) : IsMax (cap j) := by
    intro y lexy
    by_contra notLe
    have edge : strict (rowsFromLower n (base ++ columns)) (cap j).val y.val = true :=
      lt_of_le_not_ge lexy notLe
    rw [strict_rowsFromLower n (base ++ columns) (cap j) y] at edge
    have small := col_lt_of_bounded bounded y.val
    have small' : ((base ++ columns)[y.val]?.getD 0) < 2 ^ (cap j).val :=
      small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow small').symm.trans edge)
  let embed : Fin (n - base.length + 1) → maxima (CategoryOrder ord) :=
    Fin.cases ⟨i, mem_maxima.mpr isMax⟩ (fun j => ⟨cap j, mem_maxima.mpr (capMax j)⟩)
  have inj : Function.Injective embed := by
    intro a b h
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · have same := congrArg (fun j : maxima (CategoryOrder ord) => j.val.val) h
      simp only [embed, Fin.cases_zero, Fin.cases_succ, cap] at same
      omega
    · have same := congrArg (fun j : maxima (CategoryOrder ord) => j.val.val) h
      simp only [embed, Fin.cases_zero, Fin.cases_succ, cap] at same
      omega
    · have same := congrArg (fun j : maxima (CategoryOrder ord) => j.val.val) h
      simp only [embed, Fin.cases_succ, cap] at same
      congr 1
      exact Fin.ext (Nat.add_left_cancel same)
  have tooMany := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_fin, Fintype.card_coe, ← maxCount_eq ord, maximaCount] at tooMany
  omega

private theorem count_two_from_two_members {α : Type*} {p : α → Bool} {xs : List α}
    {a b : α} (differ : a ≠ b) (aIn : a ∈ xs) (bIn : b ∈ xs)
    (aYes : p a = true) (bYes : p b = true) :
    2 ≤ xs.countP p := by
  rw [List.countP_eq_length_filter]
  have first : a ∈ xs.filter p := List.mem_filter.mpr ⟨aIn, aYes⟩
  have second : b ∈ xs.filter p := List.mem_filter.mpr ⟨bIn, bYes⟩
  have positive := List.length_pos_of_mem first
  by_contra! bad
  obtain ⟨only, atOne⟩ := List.length_eq_one_iff.mp (by omega : (xs.filter p).length = 1)
  rw [atOne] at first second
  exact differ ((List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm)

private theorem all_lower_cover_count {n : Nat} {base columns : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ columns)))
    (heads : base.length ≤ n)
    (bounded : ∀ col ∈ base ++ columns, col < 2 ^ base.length)
    (maximaCount : maxCount n (rowsFromLower n (base ++ columns)) = n - base.length)
    (noBeat : NoBeat (CategoryOrder ord))
    (p : Fin base.length) :
    2 ≤ (List.finRange n).countP fun j =>
      (immediatePredecessors base ((base ++ columns)[j.val]?.getD 0)).testBit p.val := by
  let x : CategoryOrder ord := ⟨p.val, p.isLt.trans_le heads⟩
  have notMax := bottom_not_max ord bounded maximaCount x p.isLt
  obtain ⟨u, v, distinct, hu, hv⟩ :=
    exists_two_covers x (not_isMax_iff.mp notMax) (noBeat x).1
  exact count_two_from_two_members distinct (List.mem_finRange u) (List.mem_finRange v)
    (immediate_sound ord heads x u p.isLt hu) (immediate_sound ord heads x v p.isLt hv)


structure CoverState where
  once : Nat
  twice : Nat

def CoverState.add (state : CoverState) (cover : Nat) : CoverState :=
  ⟨state.once ||| cover, state.twice ||| (state.once &&& cover)⟩

def allCovered (head mask : Nat) : Bool :=
  ((mask &&& fullMask head) == fullMask head)

private theorem allCovered_iff (head mask : Nat) :
    allCovered head mask = true ↔ ∀ i < head, mask.testBit i = true := by
  simp only [allCovered, beq_iff_eq]
  constructor
  · intro equal i hi
    have eq := congrArg (fun p : Nat => p.testBit i) equal
    simpa [Nat.testBit_and, fullMask, testBit_extensionMask, hi] using eq
  · intro bits
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i < head
    · simp [Nat.testBit_and, fullMask, testBit_extensionMask, lt, bits i lt]
    · simp [Nat.testBit_and, fullMask, testBit_extensionMask, lt]

private theorem twice_fold_iff (state : CoverState) (covers : List Nat) (i : Nat) :
    ((covers.foldl CoverState.add state).twice).testBit i = true ↔
      state.twice.testBit i = true ∨
        2 ≤ (if state.once.testBit i then 1 else 0) + covers.countP (·.testBit i) := by
  induction covers generalizing state with
  | nil =>
    simp only [List.foldl_nil, List.countP_nil, Nat.add_zero]
    cases h : state.once.testBit i <;> simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    simp only [CoverState.add, Nat.testBit_and, Nat.testBit_or]
    cases t : state.twice.testBit i <;>
      cases o : state.once.testBit i <;> cases h : hd.testBit i <;> simp [t, o, h] <;> try omega
    rw [← List.countP_pos_iff]
    omega

private theorem needed_before_last {head : Nat} {state : CoverState} {new : Nat}
    (after : allCovered head (state.add new).twice = true) :
    allCovered head (state.once ||| state.twice) = true := by
  apply (allCovered_iff _ _).mpr
  intro i hi
  have yes := (allCovered_iff _ _).mp after i hi
  simp only [CoverState.add, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at *
  tauto

/-- Check sorted top columns, pruning a branch if there is no way to obtain
two immediate covers when only one column remains. -/
def allCoverTops (head : Nat) (choices : List (Nat × Nat)) :
    Nat → CoverState → (List Nat → Bool) → Bool
  | 0, state, test => !allCovered head state.twice || test []
  | k + 1, state, test =>
      if k == 0 && !allCovered head (state.once ||| state.twice) then true
      else choices.all fun first =>
        allCoverTops head (choices.filter fun y => decide (first.1 ≤ y.1))
          k (state.add first.2) (fun rest => test (first.1 :: rest))

open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

private theorem allCoverTops_sound (base : List Nat) (choices : List (Nat × Nat))
    (annotated : ∀ c ∈ choices, c.2 = immediatePredecessors base c.1)
    (k : Nat) (state : CoverState) (test : List Nat → Bool) {top : List Nat}
    (listed : top ∈ listsNondecreasing (choices.map Prod.fst) k)
    (enough : allCovered base.length
      ((top.map (immediatePredecessors base)).foldl CoverState.add state).twice = true)
    (evaluated : allCoverTops base.length choices k state test = true) :
    test top = true := by
  induction k generalizing choices test top state with
  | zero =>
    have nil : top = [] := by simpa [listsNondecreasing] using listed
    subst top
    have pos : allCovered base.length state.twice = true := enough
    simpa [allCoverTops, pos] using evaluated
  | succ k ih =>
    obtain ⟨first, firstListed, restMapped⟩ := List.mem_flatMap.mp listed
    obtain ⟨item, itemListed, rfl⟩ := List.mem_map.mp firstListed
    obtain ⟨rest, restListed, rfl⟩ := List.mem_map.mp restMapped
    let nextState := state.add item.2
    have pos : allCovered base.length
        ((rest.map (immediatePredecessors base)).foldl CoverState.add nextState).twice = true := by
      simpa only [List.map_cons, List.foldl_cons, nextState, annotated item itemListed] using enough
    have gate : (k == 0 && !allCovered base.length (state.once ||| state.twice)) = false := by
      apply Bool.eq_false_iff.mpr
      intro excluded
      obtain ⟨kZero, prior⟩ := Bool.and_eq_true_iff.mp excluded
      have eq : k = 0 := beq_iff_eq.mp kZero
      have nil : rest = [] := by simpa [listsNondecreasing, eq] using restListed
      have yes : allCovered base.length nextState.twice = true := by simpa [nil] using pos
      have := needed_before_last yes
      simp [this] at prior
    simp only [allCoverTops, gate, Bool.false_eq_true, if_false] at evaluated
    let more := choices.filter fun y => decide (item.1 ≤ y.1)
    have ann' : ∀ c ∈ more, c.2 = immediatePredecessors base c.1 := by
      intro c found
      exact annotated c (List.mem_filter.mp found).1
    have remains : rest ∈ listsNondecreasing (more.map Prod.fst) k := by
      simpa only [more, List.filter_map, Function.comp_def] using restListed
    exact ih more ann' nextState (fun rest => test (item.1 :: rest)) remains pos
      (List.all_eq_true.mp evaluated item itemListed)


def coverColumns (base : List Nat) (cols : List Nat) : List Nat :=
  cols.map (immediatePredecessors base)

def initialCoverState : CoverState := ⟨0, 0⟩

/-- Stream tops after precomputing the masks of immediate predecessors. -/
def prefixCheckCovered (n m k a : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  let candidates := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTops base.length candidates k state fun tops =>
    noBeatCheckFast n m k a sources targets (rowsFromLowerFast (n+1) (base ++ tops))

private theorem prefixesFacts {m t : Nat} {base : List Nat} (listed : base ∈ prefixes m t) :
    base.length = m+t ∧ ∀ c ∈ base, c < 2 ^ base.length := by
  induction t generalizing base with
  | zero =>
    have exactBase : base = List.replicate m 0 := by simpa [prefixes] using listed
    subst base
    simp [Nat.two_pow_pos]
  | succ t ih =>
    obtain ⟨old, oldListed, next⟩ := List.mem_flatMap.mp listed
    obtain ⟨new, newListed, rfl⟩ := List.mem_map.mp next
    obtain ⟨oldLen, oldBound⟩ := ih oldListed
    have newBound := List.mem_range.mp (List.mem_filter.mp newListed).1
    have mono : 2 ^ old.length ≤ 2 ^ (old ++ [new]).length :=
      Nat.pow_le_pow_right (by decide) (by simp)
    constructor
    · simp [oldLen]
      omega
    · intro c member
      rcases List.mem_append.mp member with old | hitNew
      · exact (oldBound c old).trans_le mono
      · rcases List.mem_singleton.mp hitNew with rfl
        exact newBound.trans_le mono

private theorem nondecreasingFacts {k : Nat} {choices top : List Nat}
    (listed : top ∈ listsNondecreasing choices k) :
    top.length = k ∧ ∀ c ∈ top, c ∈ choices := by
  induction k generalizing choices top with
  | zero =>
    have eq : top = [] := by simpa [listsNondecreasing] using listed
    simp [eq]
  | succ k ih =>
    obtain ⟨first, firstListed, restMapped⟩ := List.mem_flatMap.mp listed
    obtain ⟨rest, restListed, rfl⟩ := List.mem_map.mp restMapped
    obtain ⟨restLen, restMem⟩ := ih restListed
    refine ⟨by simp [restLen], fun c member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · exact firstListed
    · exact (List.mem_filter.mp (restMem c inRest)).1

private theorem allIndexedCols (cs : List Nat) (n : Nat) (lengthEq : cs.length = n) :
    (List.finRange n).map (fun j => cs[j.val]?.getD 0) = cs := by
  subst n
  apply List.ext_getElem (by simp)
  intro i leftBound rightBound
  simp [List.getElem?_eq_getElem rightBound]

private theorem goodCoverage {n : Nat} {base top : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    (lengthEq : (base ++ top).length = n)
    (bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length)
    (maximaCount : maxCount n (rowsFromLower n (base ++ top)) = n-base.length)
    (noBeat : NoBeat (CategoryOrder ord)) :
    allCovered base.length
      ((coverColumns base top).foldl CoverState.add
        ((coverColumns base base).foldl CoverState.add initialCoverState)).twice = true := by
  rw [← List.foldl_append]
  apply (allCovered_iff _ _).mpr
  intro i hi
  have needs := all_lower_cover_count ord (by simp at lengthEq; omega) bounded maximaCount noBeat ⟨i,hi⟩
  have two : 2 ≤ (coverColumns base (base ++ top)).countP (·.testBit i) := by
    rw [coverColumns, List.countP_map, ← allIndexedCols (base ++ top) n lengthEq, List.countP_map]
    simpa only [Function.comp_def] using needs
  simp only [coverColumns, List.map_append, twice_fold_iff, initialCoverState,
    Nat.zero_testBit, Bool.false_eq_true, false_or, if_false, Nat.zero_add] at *
  exact two

theorem prefixCheckCovered_sound
    {n m t k a : Nat} {sources targets : List Rows} {base top : List Nat}
    (size : m+t+k = n+1)
    (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) k)
    (ord : StrictOrder (n+1) (rowsFromLower (n+1) (base ++ top)))
    (maximaCount : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = k)
    (noBeat : NoBeat (CategoryOrder ord))
    (checked : prefixCheckCovered n m k a sources targets base = true) :
    R490FloorChecks.noBeatCheck n m k a sources targets (rowsFromLower (n+1) (base ++ top)) = true := by
  obtain ⟨baseLen, baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨topLen, topMem⟩ := nondecreasingFacts topListed
  have lengthAll : (base ++ top).length = n+1 := by simp [baseLen, topLen, size]
  have bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length := by
    intro col found
    rcases List.mem_append.mp found with lower | upper
    · exact baseBounds col lower
    · exact List.mem_range.mp (List.mem_filter.mp (topMem col upper)).1
  have maxCount' : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = (n+1)-base.length := by
    rw [maximaCount, baseLen]
    omega
  have enough := goodCoverage ord lengthAll bounded maxCount' noBeat
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  have capsListed : top ∈ listsNondecreasing (caps.map Prod.fst) k := by
    simpa [caps, List.map_map, Function.comp_def] using topListed
  have annotation : ∀ c ∈ caps, c.2 = immediatePredecessors base c.1 := by
    intro c listed
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp listed
    rfl
  have checkedFast := allCoverTops_sound base caps annotation k _ _ capsListed enough checked
  simpa only [noBeatCheckFast_eq, rowsFromLowerFast_eq] using checkedFast



#print axioms prefixCheckCovered_sound

end FiniteTopology.R490FloorChecks.CoverGate
