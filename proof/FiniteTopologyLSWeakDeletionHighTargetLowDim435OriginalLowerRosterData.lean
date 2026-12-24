module

public import FiniteTopologyLSWeakDeletionCanonicalDoubleSupportLocalRoster

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def lowDim435OriginalLowerRoster : List Rows :=
  [
  [0, 0, 0, 0, 3, 3, 3],
  [0, 0, 0, 0, 3, 3, 5],
  [0, 0, 0, 0, 3, 3, 7],
  [0, 0, 0, 0, 3, 3, 12],
  [0, 0, 0, 0, 3, 3, 13],
  [0, 0, 0, 0, 3, 3, 15],
  [0, 0, 0, 0, 3, 3, 23],
  [0, 0, 0, 0, 3, 3, 31],
  [0, 0, 0, 0, 3, 3, 51],
  [0, 0, 0, 0, 3, 3, 55],
  [0, 0, 0, 0, 3, 3, 63],
  [0, 0, 0, 0, 3, 5, 6],
  [0, 0, 0, 0, 3, 5, 7],
  [0, 0, 0, 0, 3, 5, 9],
  [0, 0, 0, 0, 3, 5, 10],
  [0, 0, 0, 0, 3, 5, 11],
  [0, 0, 0, 0, 3, 5, 14],
  [0, 0, 0, 0, 3, 5, 15],
  [0, 0, 0, 0, 3, 5, 23],
  [0, 0, 0, 0, 3, 5, 27],
  [0, 0, 0, 0, 3, 5, 31],
  [0, 0, 0, 0, 3, 5, 55],
  [0, 0, 0, 0, 3, 5, 63],
  [0, 0, 0, 0, 3, 7, 7],
  [0, 0, 0, 0, 3, 7, 11],
  [0, 0, 0, 0, 3, 7, 12],
  [0, 0, 0, 0, 3, 7, 13],
  [0, 0, 0, 0, 3, 7, 15],
  [0, 0, 0, 0, 3, 7, 23],
  [0, 0, 0, 0, 3, 7, 27],
  [0, 0, 0, 0, 3, 7, 31],
  [0, 0, 0, 0, 3, 7, 47],
  [0, 0, 0, 0, 3, 7, 55],
  [0, 0, 0, 0, 3, 7, 63],
  [0, 0, 0, 0, 3, 12, 15],
  [0, 0, 0, 0, 3, 12, 23],
  [0, 0, 0, 0, 3, 12, 31],
  [0, 0, 0, 0, 3, 12, 63],
  [0, 0, 0, 0, 3, 13, 13],
  [0, 0, 0, 0, 3, 13, 14],
  [0, 0, 0, 0, 3, 13, 15],
  [0, 0, 0, 0, 3, 13, 23],
  [0, 0, 0, 0, 3, 13, 31],
  [0, 0, 0, 0, 3, 13, 47],
  [0, 0, 0, 0, 3, 13, 63],
  [0, 0, 0, 0, 3, 15, 15],
  [0, 0, 0, 0, 3, 15, 23],
  [0, 0, 0, 0, 3, 15, 31],
  [0, 0, 0, 0, 3, 15, 63],
  [0, 0, 0, 0, 3, 23, 23],
  [0, 0, 0, 0, 3, 23, 27],
  [0, 0, 0, 0, 3, 23, 31],
  [0, 0, 0, 0, 3, 23, 63],
  [0, 0, 0, 0, 3, 31, 31],
  [0, 0, 0, 0, 7, 7, 7],
  [0, 0, 0, 0, 7, 7, 11],
  [0, 0, 0, 0, 7, 7, 15],
  [0, 0, 0, 0, 7, 7, 31],
  [0, 0, 0, 0, 7, 7, 55],
  [0, 0, 0, 0, 7, 7, 63],
  [0, 0, 0, 0, 7, 11, 13],
  [0, 0, 0, 0, 7, 11, 15],
  [0, 0, 0, 0, 7, 11, 31],
  [0, 0, 0, 0, 7, 11, 63],
  [0, 0, 0, 0, 7, 15, 15],
  [0, 0, 0, 0, 7, 15, 31],
  [0, 0, 0, 0, 7, 15, 63],
  [0, 0, 0, 0, 7, 31, 31],
  [0, 0, 0, 0, 15, 15, 15],
  [0, 0, 0, 0, 15, 15, 63]
]

theorem lowDim435OriginalLowerRoster_length : lowDim435OriginalLowerRoster.length = 70 := by rfl

def lowDim435OriginalLowerTest (initial : Rows) : Bool :=
  (lowDim435OriginalLowerRoster.any fun row => row == initial) || !canonicalLowerCheck 4 3 initial

theorem lowDim435OriginalLowerSuffix_of_choices {steps : Nat} {base : Rows} {check : Rows → Bool}
    (checked : ∀ mask ∈ upperChoices base,
      allNonzeroSuffix steps (base ++ [mask]) check = true) :
    allNonzeroSuffix (steps + 1) base check = true := by
  rw [allNonzeroSuffix]
  apply List.all_eq_true.mpr
  intro mask inRange
  by_cases legal : (mask != 0 && lowerClosed base mask && nonprincipalLower base mask) = true
  · have present : mask ∈ upperChoices base := List.mem_filter.mpr ⟨inRange, legal⟩
    simpa only [legal, Bool.not_true, Bool.false_or] using checked mask present
  · simp [Bool.eq_false_iff.mpr legal]

#print axioms lowDim435OriginalLowerSuffix_of_choices

end FiniteTopology.HighTarget
