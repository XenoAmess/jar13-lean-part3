module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterData
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

open private allWithoutDownBeat_of_minimaPrefix from FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def canonicalLowerThreeFour : List Rows := [
  [0, 0, 0, 3, 3, 3, 3],
  [0, 0, 0, 3, 3, 3, 5],
  [0, 0, 0, 3, 3, 3, 7],
  [0, 0, 0, 3, 3, 3, 15],
  [0, 0, 0, 3, 3, 3, 27],
  [0, 0, 0, 3, 3, 3, 31],
  [0, 0, 0, 3, 3, 3, 59],
  [0, 0, 0, 3, 3, 3, 63],
  [0, 0, 0, 3, 3, 5, 5],
  [0, 0, 0, 3, 3, 5, 6],
  [0, 0, 0, 3, 3, 5, 7],
  [0, 0, 0, 3, 3, 5, 15],
  [0, 0, 0, 3, 3, 5, 27],
  [0, 0, 0, 3, 3, 5, 31],
  [0, 0, 0, 3, 3, 5, 39],
  [0, 0, 0, 3, 3, 5, 47],
  [0, 0, 0, 3, 3, 5, 63],
  [0, 0, 0, 3, 3, 7, 7],
  [0, 0, 0, 3, 3, 7, 15],
  [0, 0, 0, 3, 3, 7, 27],
  [0, 0, 0, 3, 3, 7, 31],
  [0, 0, 0, 3, 3, 7, 47],
  [0, 0, 0, 3, 3, 7, 63],
  [0, 0, 0, 3, 3, 15, 15],
  [0, 0, 0, 3, 3, 15, 23],
  [0, 0, 0, 3, 3, 15, 27],
  [0, 0, 0, 3, 3, 15, 31],
  [0, 0, 0, 3, 3, 15, 63],
  [0, 0, 0, 3, 3, 27, 27],
  [0, 0, 0, 3, 3, 27, 31],
  [0, 0, 0, 3, 3, 27, 63],
  [0, 0, 0, 3, 3, 31, 31],
  [0, 0, 0, 3, 5, 6, 7],
  [0, 0, 0, 3, 5, 6, 15],
  [0, 0, 0, 3, 5, 6, 31],
  [0, 0, 0, 3, 5, 6, 63],
  [0, 0, 0, 3, 5, 7, 7],
  [0, 0, 0, 3, 5, 7, 15],
  [0, 0, 0, 3, 5, 7, 31],
  [0, 0, 0, 3, 5, 7, 47],
  [0, 0, 0, 3, 5, 7, 63],
  [0, 0, 0, 3, 5, 15, 15],
  [0, 0, 0, 3, 5, 15, 23],
  [0, 0, 0, 3, 5, 15, 31],
  [0, 0, 0, 3, 5, 15, 63],
  [0, 0, 0, 3, 5, 31, 31],
  [0, 0, 0, 3, 7, 7, 7],
  [0, 0, 0, 3, 7, 7, 15],
  [0, 0, 0, 3, 7, 7, 31],
  [0, 0, 0, 3, 7, 7, 55],
  [0, 0, 0, 3, 7, 7, 63],
  [0, 0, 0, 3, 7, 15, 15],
  [0, 0, 0, 3, 7, 15, 31],
  [0, 0, 0, 3, 7, 15, 63],
  [0, 0, 0, 3, 7, 31, 31],
  [0, 0, 0, 3, 15, 15, 15],
  [0, 0, 0, 3, 15, 15, 63],
  [0, 0, 0, 7, 7, 7, 7],
  [0, 0, 0, 7, 7, 7, 31],
  [0, 0, 0, 7, 7, 7, 63],
  [0, 0, 0, 7, 7, 31, 31]
]


theorem canonicalLowerThreeFour_size : canonicalLowerThreeFour.length = 61 := by rfl

def canonicalLowerThreeFourTest (initial : Rows) : Bool :=
  (canonicalLowerThreeFour.any fun row => row == initial) || !canonicalLowerCheck 3 4 initial

theorem canonicalLowerThreeFourTest_of_decreasing {initial perm : Rows}
    (permitted : perm ∈ lowerPermutations 3 4)
    (smaller : lexLess (movePrefix 7 initial perm) initial = true) :
    canonicalLowerThreeFourTest initial = true := by
  have noncanonical : canonicalLowerCheck 3 4 initial = false := by
    apply Bool.eq_false_iff.mpr
    intro canonical
    have check := List.all_eq_true.mp canonical perm permitted
    simp [smaller] at check
  simp [canonicalLowerThreeFourTest, noncanonical]

theorem mem_canonicalLowerRoster_of_checked {k m : Nat} {initial : Rows} {roster : List Rows}
    (checked : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !canonicalLowerCheck k m initial) = true)
    (enumerated : initial ∈ withoutDownBeat (k+m))
    (minima : initialMinima k initial = true)
    (canonical : canonicalLowerCheck k m initial = true) : initial ∈ roster := by
  have verified := allWithoutDownBeat_of_minimaPrefix checked
  rw [allWithoutDownBeat_eq] at verified
  have found := List.all_eq_true.mp verified initial enumerated
  simp only [minima,canonical,Bool.not_true,Bool.false_or,Bool.or_false] at found
  obtain ⟨row, present, compared⟩ := List.any_eq_true.mp found
  rwa [beq_iff_eq.mp compared] at present

theorem canonicalLowerThreeFourPerm001 : [0, 1, 2, 3, 4, 6, 5] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm002 : [0, 1, 2, 3, 5, 4, 6] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm006 : [0, 1, 2, 4, 3, 5, 6] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm024 : [0, 2, 1, 3, 4, 5, 6] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm030 : [0, 2, 1, 4, 3, 5, 6] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm048 : [1, 0, 2, 3, 4, 5, 6] ∈ lowerPermutations 3 4 := by decide +kernel
theorem canonicalLowerThreeFourPerm050 : [1, 0, 2, 3, 5, 4, 6] ∈ lowerPermutations 3 4 := by decide +kernel

#print axioms canonicalLowerThreeFourTest_of_decreasing
#print axioms mem_canonicalLowerRoster_of_checked

end FiniteTopology.SortedLayerCatalogue
