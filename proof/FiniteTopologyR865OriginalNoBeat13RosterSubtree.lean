module

public import FiniteTopologyR865OriginalNoBeat13EarlySubtreeGate

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts WeakDeletionMaskedBeat

/-- The list of maxima, read from the existing strict row bitmasks. -/
def originalNoBeatFastTips (n : Nat) (r : Rows) : List (Fin n) :=
  (List.finRange n).filter (fun x => extensionAbove n r x.val == 0)

private theorem originalNoBeat_noSuccessor_bits {n : Nat} (r : Rows) (x : Fin n) :
    (extensionAbove n r x.val == 0) = noSuccessor r x := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, noSuccessor, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true']
  constructor
  · intro noUpper y
    have bits := congrArg (fun mask : Nat => mask.testBit y.val) noUpper
    simpa [extensionAbove, row, strict, Nat.testBit_mod_two_pow, y.isLt] using bits
  · intro noUpper
    apply Nat.eq_of_testBit_eq
    intro bit
    by_cases within : bit < n
    · simpa [extensionAbove, row, strict, Nat.testBit_mod_two_pow, within] using noUpper ⟨bit, within⟩
    · simp [extensionAbove, Nat.testBit_mod_two_pow, within]

theorem originalNoBeatFastTips_eq (n : Nat) (r : Rows) :
    originalNoBeatFastTips n r = (List.finRange n).filter (noSuccessor r) := by
  unfold originalNoBeatFastTips
  rw [show (fun x : Fin n => extensionAbove n r x.val == 0) = noSuccessor r from
    funext (originalNoBeat_noSuccessor_bits r)]

def originalNoBeatMinimaDegreeCached (n m : Nat) (r : Rows) : Bool :=
  let degrees := ((List.range m).map (upperDegree n r)).toArray
  (List.range m).all fun i => (List.range m).all fun j =>
    !(i ≤ j) || degrees[i]?.getD 0 ≤ degrees[j]?.getD 0

theorem originalNoBeatMinimaDegreeCached_eq (n m : Nat) (r : Rows) :
    originalNoBeatMinimaDegreeCached n m r = minimaDegreeSorted n m r := by
  have degree (i : Nat) (inside : i ∈ List.range m) :
      (((List.range m).map (upperDegree n r)).toArray[i]?).getD 0 = upperDegree n r i := by
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range (List.mem_range.mp inside),
      Option.map_some, Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  simp only [originalNoBeatMinimaDegreeCached, minimaDegreeSorted, List.all_eq_true]
  constructor <;> intro checked i hi j hj
  · simpa only [degree i hi, degree j hj] using checked i hi j hj
  · simpa only [degree i hi, degree j hj] using checked i hi j hj

/-- Reuses one maximum list for the cardinality gate and for the categorical cover test. -/
def originalNoBeat13RosterCheck (m : Nat) (r : Rows) : Bool :=
  let tips := originalNoBeatFastTips 13 r
  let up := upperMasks 13 r
  let down := lowerMasks 13 r
  (!originalNoBeatMinimaDegreeCached 13 m r || tips.length != 7) ||
  ((List.finRange 13).any (maskedBeat up down (fullMask 13)) || disconnectedRow 13 r) ||
  (tips.any fun a => tips.any fun b => (a != b) && maskedGreedy up down 13 (pairMask down a b)) ||
  markedCoverFloorCached 12 4 originalNoBeat13LargeTargetRows r

theorem originalNoBeat13RosterCheck_eq (m : Nat) (r : Rows) :
    originalNoBeat13RosterCheck m r =
      noBeatCheckFast 12 m 7 7 [] originalNoBeat13LargeTargetRows r := by
  simp only [originalNoBeat13RosterCheck, noBeatCheckFast, originalNoBeatFastTips_eq,
    originalNoBeatMinimaDegreeCached_eq, maxCount, pairCheckFast, decide_true,
    Bool.true_and, List.contains_nil, Bool.or_false]

def originalLargeTopSubtreeCheckRoster (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  let ctx := originalLargeTopStateAfter m t i path
  allCoverTopsEarly base.length ctx.available k ctx.covered fun rest =>
    originalNoBeat13RosterCheck m (rowsFromLowerFast 13 (base ++ (ctx.labels ++ rest)))

theorem original_large_top_subtree_check_roster_eq
    (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) :
    originalLargeTopSubtreeCheckRoster m t i path k = originalLargeTopSubtreeCheck m t i path k := by
  simp only [originalLargeTopSubtreeCheckRoster, originalNoBeat13RosterCheck_eq,
    ← original_large_top_subtree_check_early_eq, originalLargeTopSubtreeCheckEarly]

#print axioms originalNoBeatFastTips_eq
#print axioms originalNoBeatMinimaDegreeCached_eq
#print axioms original_large_top_subtree_check_roster_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
