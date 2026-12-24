module

public import FiniteTopologyR865OriginalNoBeat13OrderedTopSubtrees
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyR490ArchivedCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open private allCovered_iff from FiniteTopologyR490ArchivedCoverGate

/-- A point which still lacks two covers cannot acquire a second one if
every available column misses that point. This skips whole top subtrees. -/
theorem allCoverTops_of_unavailable_cover
    {head i : Nat} (within : i < head) (choices : List (Nat × Nat))
    (k : Nat) (state : CoverState) (test : List Nat → Bool)
    (short : state.twice.testBit i = false)
    (absent : ∀ c ∈ choices, c.2.testBit i = false) :
    allCoverTops head choices k state test = true := by
  induction k generalizing choices state test with
  | zero =>
    have failed : allCovered head state.twice = false :=
      Bool.eq_false_iff.mpr (fun good => by
        have bit := (allCovered_iff head state.twice).mp good i within
        simp [short] at bit)
    simp [allCoverTops, failed]
  | succ k ih =>
    simp only [allCoverTops]
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro c choice
      have nextShort : (state.add c.2).twice.testBit i = false := by
        simp [CoverState.add, Nat.testBit_or, Nat.testBit_and, short, absent c choice]
      exact ih _ _ _ nextShort fun d member => absent d (List.mem_filter.mp member).1

def availableCoverUnion (choices : List (Nat × Nat)) (initial : Nat) : Nat :=
  choices.foldl (fun acc column => acc ||| column.2) initial

private theorem absent_bits_of_union {choices : List (Nat × Nat)} {initial i : Nat}
    (miss : (availableCoverUnion choices initial).testBit i = false) :
    initial.testBit i = false ∧ ∀ c ∈ choices, c.2.testBit i = false := by
  induction choices generalizing initial with
  | nil => simp [availableCoverUnion] at miss ⊢; exact miss
  | cons c rest ih =>
    have next : (availableCoverUnion rest (initial ||| c.2)).testBit i = false := miss
    obtain ⟨both, misses⟩ := ih next
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at both
    refine ⟨both.1, ?_⟩
    intro d member
    rcases List.mem_cons.mp member with rfl | later
    · exact both.2
    · exact misses d later

theorem allCoverTops_of_insufficient_union {head : Nat} {choices : List (Nat × Nat)}
    {state : CoverState} (k : Nat) (test : List Nat → Bool)
    (bad : allCovered head (availableCoverUnion choices state.twice) = false) :
    allCoverTops head choices k state test = true := by
  classical
  have absent : ∃ i < head, (availableCoverUnion choices state.twice).testBit i = false := by
    by_contra! all
    have good : allCovered head (availableCoverUnion choices state.twice) = true :=
      (allCovered_iff _ _).mpr fun i hi => Bool.eq_true_of_not_eq_false (all i hi)
    simp [bad] at good
  obtain ⟨i, inRange, noBit⟩ := absent
  obtain ⟨short, none⟩ := absent_bits_of_union noBit
  exact allCoverTops_of_unavailable_cover inRange choices k state test short none

def allCoverTopsEarly (head : Nat) (choices : List (Nat × Nat)) :
    Nat → CoverState → (List Nat → Bool) → Bool
  | 0, state, test => allCoverTops head choices 0 state test
  | k + 1, state, test =>
      if !allCovered head (availableCoverUnion choices state.twice) ||
          (k == 0 && !allCovered head (state.once ||| state.twice)) then true
      else choices.all fun first =>
        allCoverTopsEarly head (choices.filter fun y => decide (first.1 ≤ y.1))
          k (state.add first.2) (fun rest => test (first.1 :: rest))

theorem allCoverTopsEarly_eq (head : Nat) (choices : List (Nat × Nat))
    (k : Nat) (state : CoverState) (test : List Nat → Bool) :
    allCoverTopsEarly head choices k state test = allCoverTops head choices k state test := by
  induction k generalizing choices state test with
  | zero => rfl
  | succ k ih =>
    cases coverage : allCovered head (availableCoverUnion choices state.twice) with
    | false =>
        rw [allCoverTops_of_insufficient_union (k+1) test coverage]
        simp [allCoverTopsEarly, coverage]
    | true =>
        simp only [allCoverTopsEarly, allCoverTops, coverage, Bool.not_true, Bool.false_or]
        simp only [ih]

#print axioms allCoverTopsEarly_eq

end FiniteTopology.R490FloorChecks.CoverGate
