module

public import FiniteTopologyR490ArchivedLastCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open WeakDeletionLevelLayouts WeakDeletionMaskedBeat ObstructionStructure

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- Stream sorted multisets by keeping the current suffix after using its head. -/
def allCoverTopsSorted (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (test : List Nat → Bool) : Bool :=
  match k, choices with
  | 0, _ => !allCovered head state.twice || test []
  | 1, _ =>
    if !allCovered head (state.once ||| state.twice) then true
    else choices.all fun last =>
      !allCovered head (state.add last.2).twice || test [last.1]
  | _+2, [] => true
  | k+2, first :: more =>
    allCoverTopsSorted head (first :: more) (k+1) (state.add first.2)
      (fun rest => test (first.1 :: rest)) &&
    allCoverTopsSorted head more (k+2) state test
termination_by k + choices.length

theorem allCoverTopsSorted_eq (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (test : List Nat → Bool)
    (sorted : choices.Pairwise fun x y => x.1 < y.1) :
    allCoverTopsSorted head choices k state test = allCoverTopsLast head choices k state test := by
  cases k with
  | zero => simp [allCoverTopsSorted, allCoverTopsLast]
  | succ k =>
    cases k with
    | zero => simp [allCoverTopsSorted, allCoverTopsLast]
    | succ k =>
      cases choices with
      | nil => simp [allCoverTopsSorted, allCoverTopsLast]
      | cons first more =>
        obtain ⟨aboveHead, restSorted⟩ := List.pairwise_cons.mp sorted
        have self : (first :: more).filter (fun y => decide (first.1 ≤ y.1)) = first :: more := by
          apply List.filter_eq_self.mpr
          intro y hy
          rcases List.mem_cons.mp hy with rfl | found
          · simp
          · exact decide_eq_true (aboveHead y found).le
        have sameTails (c : Nat × Nat) (listed : c ∈ more) :
            (first :: more).filter (fun y => decide (c.1 ≤ y.1)) =
              more.filter (fun y => decide (c.1 ≤ y.1)) := by
          simp [List.filter_cons, Nat.not_le_of_gt (aboveHead c listed)]
        simp only [allCoverTopsSorted]
        rw [allCoverTopsSorted_eq head (first :: more) (k+1) _ _ sorted,
            allCoverTopsSorted_eq head more (k+2) state test restSorted]
        have tails :
            (more.all fun a => allCoverTopsLast head (more.filter fun y => decide (a.1 ≤ y.1))
              (k+1) (state.add a.2) (fun rest => test (a.1 :: rest))) =
            (more.all fun a => allCoverTopsLast head ((first :: more).filter fun y => decide (a.1 ≤ y.1))
              (k+1) (state.add a.2) (fun rest => test (a.1 :: rest))) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro h a ha
            simpa only [sameTails a ha] using h a ha
          · intro h a ha
            simpa only [sameTails a ha] using h a ha
        change
          (_ && (more.all _)) =
          ((allCoverTopsLast head ((first :: more).filter fun y => decide (first.1 ≤ y.1))
              (k+1) (state.add first.2) fun rest => test (first.1 :: rest)) &&
            (more.all _))
        rw [self, tails]
termination_by k + choices.length

def prefixCheckCoveredSorted (n m k a : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  let candidates := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTopsSorted base.length candidates k state fun tops =>
    noBeatCheckFast n m k a sources targets (rowsFromLowerFast (n+1) (base ++ tops))

theorem prefixCheckCoveredSorted_eq (n m k a : Nat) (sources targets : List Rows) (base : List Nat) :
    prefixCheckCoveredSorted n m k a sources targets base = prefixCheckCovered n m k a sources targets base := by
  unfold prefixCheckCoveredSorted
  rw [allCoverTopsSorted_eq]
  · exact prefixCheckCoveredLast_eq n m k a sources targets base
  · exact (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)

#print axioms allCoverTopsSorted_eq
#print axioms prefixCheckCoveredSorted_eq

end FiniteTopology.R490FloorChecks.CoverGate
