module

public import FiniteTopologyTwelveSixFourPairTemplates
public import FiniteTopologyTwelveSixFourNoBeatFast

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open R490FloorChecks.CoverGate R490FloorChecks WeakDeletionLevelLayouts Prefix

def findsPairTemplate (base : Rows) : List Nat → Bool
  | [] => false
  | x :: more => more.any (pairTemplateCheck base x) || findsPairTemplate base more

theorem findsPairTemplate_append {base : Rows} (left right : List Nat)
    (seen : findsPairTemplate base left = true) :
    findsPairTemplate base (left ++ right) = true := by
  induction left with
  | nil => simp [findsPairTemplate] at seen
  | cons x more ih =>
    rcases Bool.or_eq_true_iff.mp seen with found | after
    · have here : (more ++ right).any (pairTemplateCheck base x) = true := by
        simp only [List.any_append, found, Bool.true_or]
      simp only [List.cons_append, findsPairTemplate, here, Bool.true_or]
    · simp only [List.cons_append, findsPairTemplate, ih after, Bool.or_true]

theorem findsPairTemplate_indices {base : Rows} {tail : List Nat}
    (found : findsPairTemplate base tail = true) :
    ∃ i j : Nat, i < j ∧ j < tail.length ∧
      pairTemplateCheck base (tail[i]?.getD 0) (tail[j]?.getD 0) = true := by
  induction tail with
  | nil => simp [findsPairTemplate] at found
  | cons x more ih =>
    rcases Bool.or_eq_true_iff.mp found with onHead | onTail
    · obtain ⟨v, present, checked⟩ := List.any_eq_true.mp onHead
      obtain ⟨j, within, atJ⟩ := List.mem_iff_getElem.mp present
      refine ⟨0,j+1,by omega,by simpa using within,?_⟩
      simpa [List.getElem?_eq_getElem within, atJ] using checked
    · obtain ⟨i, j, forward, within, checked⟩ := ih onTail
      exact ⟨i+1,j+1,by omega,by simpa using within,by simpa using checked⟩

def coverTopsWithCut (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (drop test : List Nat → Bool) : Bool :=
  if drop [] then true
  else match k, choices with
  | 0, _ => !allCovered head state.twice || test []
  | 1, _ =>
    if !allCovered head (state.once ||| state.twice) then true
    else choices.all fun last =>
      !allCovered head (state.add last.2).twice || test [last.1]
  | _+2, [] => true
  | k+2, first :: more =>
    coverTopsWithCut head (first :: more) (k+1) (state.add first.2)
      (fun rest => drop (first.1 :: rest)) (fun rest => test (first.1 :: rest)) &&
    coverTopsWithCut head more (k+2) state drop test
termination_by k + choices.length

private theorem allCoverTopsSorted_of_true (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (test : List Nat → Bool) (accepted : ∀ tail, test tail = true) :
    allCoverTopsSorted head choices k state test = true := by
  match k, choices with
  | 0, _ => simp [allCoverTopsSorted, accepted]
  | 1, _ => simp [allCoverTopsSorted, accepted]
  | k+2, [] => rw [allCoverTopsSorted]
  | k+2, first :: more =>
    rw [allCoverTopsSorted, allCoverTopsSorted_of_true head (first :: more) (k+1)
      (state.add first.2) (fun rest => test (first.1 :: rest)) (fun rest => accepted _),
      allCoverTopsSorted_of_true head more (k+2) state test accepted] <;> rfl
termination_by k + choices.length

theorem coverTopsWithCut_eq (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (drop test : List Nat → Bool)
    (safe : ∀ seen rest, drop seen = true → test (seen ++ rest) = true) :
    coverTopsWithCut head choices k state drop test = allCoverTopsSorted head choices k state test := by
  by_cases now : drop [] = true
  · rw [allCoverTopsSorted_of_true head choices k state test (fun _ => safe [] _ now)]
    match k, choices with
    | 0, _ => simp [coverTopsWithCut, now]
    | 1, _ => simp [coverTopsWithCut, now]
    | k+2, [] => simp [coverTopsWithCut, now]
    | k+2, first :: more => simp [coverTopsWithCut, now]
  · match k, choices with
    | 0, _ => simp only [coverTopsWithCut, if_neg now, allCoverTopsSorted]
    | 1, _ => simp only [coverTopsWithCut, if_neg now, allCoverTopsSorted]
    | k+2, [] => simp only [coverTopsWithCut, if_neg now, allCoverTopsSorted]
    | k+2, first :: more =>
      rw [coverTopsWithCut, if_neg now, allCoverTopsSorted,
        coverTopsWithCut_eq head (first :: more) (k+1) (state.add first.2)
          (fun rest => drop (first.1 :: rest)) (fun rest => test (first.1 :: rest))
          (fun seen rest witness => safe (first.1 :: seen) rest witness),
        coverTopsWithCut_eq head more (k+2) state drop test safe]
termination_by k + choices.length

def sixTipTailCheck (m : Nat) (buckets : Array (List SourceAddress)) (base top : Rows) : Bool :=
  findsPairTemplate base top || archivedRowCheckFast m 6 buckets (rowsFromLowerFast 12 (base ++ top))

def sixTipCoveredPrefix (m : Nat) (buckets : Array (List SourceAddress)) (base : Rows) : Bool :=
  let choices := (nextMasks base).map fun column => (column, immediatePredecessors base column)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  coverTopsWithCut base.length choices 6 state (findsPairTemplate base) (sixTipTailCheck m buckets base)

theorem sixTipCoveredPrefix_eq (m : Nat) (buckets : Array (List SourceAddress)) (base : Rows) :
    sixTipCoveredPrefix m buckets base =
      allCoverTopsSorted base.length
        ((nextMasks base).map fun column => (column, immediatePredecessors base column)) 6
        ((coverColumns base base).foldl CoverState.add initialCoverState)
        (sixTipTailCheck m buckets base) := by
  apply coverTopsWithCut_eq
  intro seen rest earlier
  simp only [sixTipTailCheck, findsPairTemplate_append seen rest earlier, Bool.true_or]

#print axioms findsPairTemplate_indices
#print axioms coverTopsWithCut_eq
#print axioms sixTipCoveredPrefix_eq

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
