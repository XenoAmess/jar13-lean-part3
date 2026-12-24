module

public import FiniteTopologyModernThirteenDeepSevenSamePrefixCoreWords

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.CheckedBaseWords

set_option maxHeartbeats 0
set_option maxRecDepth 70000

def words3 : List (List Nat) := [[0, 0, 0], [0, 0, 3]]

theorem words3_audit : prefixSparseWords 3 = words3 := by
  decide +kernel

def words4 : List (List Nat) := [[0, 0, 0, 0], [0, 0, 0, 3], [0, 0, 0, 5], [0, 0, 0, 6], [0, 0, 0, 7], [0, 0, 3, 0], [0, 0, 3, 3]]

def appendFresh4 (word : List Nat) : List (List Nat) :=
  (((List.range (2^3)).map fun last => word ++ [last])).filter fun long =>
    let r := triangularRows 4 (maskAt long)
    baseValid 4 r && baseHasNoDownBeat 4 r

theorem words4_audit : prefixSparseWords 4 = words4 := by
  rw [prefixSparseWords,words3_audit]
  change (words3.flatMap appendFresh4) = words4
  decide +kernel

def words5 : List (List Nat) := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 3], [0, 0, 0, 0, 5], [0, 0, 0, 0, 6], [0, 0, 0, 0, 7], [0, 0, 0, 0, 9], [0, 0, 0, 0, 10], [0, 0, 0, 0, 11], [0, 0, 0, 0, 12], [0, 0, 0, 0, 13], [0, 0, 0, 0, 14], [0, 0, 0, 0, 15], [0, 0, 0, 3, 0], [0, 0, 0, 3, 3], [0, 0, 0, 3, 5], [0, 0, 0, 3, 6], [0, 0, 0, 3, 7], [0, 0, 0, 3, 15], [0, 0, 0, 5, 0], [0, 0, 0, 5, 3], [0, 0, 0, 5, 5], [0, 0, 0, 5, 6], [0, 0, 0, 5, 7], [0, 0, 0, 5, 15], [0, 0, 0, 6, 0], [0, 0, 0, 6, 3], [0, 0, 0, 6, 5], [0, 0, 0, 6, 6], [0, 0, 0, 6, 7], [0, 0, 0, 6, 15], [0, 0, 0, 7, 0], [0, 0, 0, 7, 3], [0, 0, 0, 7, 5], [0, 0, 0, 7, 6], [0, 0, 0, 7, 7], [0, 0, 3, 0, 0], [0, 0, 3, 0, 3], [0, 0, 3, 0, 9], [0, 0, 3, 0, 10], [0, 0, 3, 0, 11], [0, 0, 3, 0, 15], [0, 0, 3, 3, 0], [0, 0, 3, 3, 3], [0, 0, 3, 3, 15]]

def appendFresh5 (word : List Nat) : List (List Nat) :=
  (((List.range (2^4)).map fun last => word ++ [last])).filter fun long =>
    let r := triangularRows 5 (maskAt long)
    baseValid 5 r && baseHasNoDownBeat 5 r

theorem words5_audit : prefixSparseWords 5 = words5 := by
  rw [prefixSparseWords,words4_audit]
  change (words4.flatMap appendFresh5) = words5
  decide +kernel

#print axioms words3_audit
#print axioms words4_audit
#print axioms words5_audit

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.CheckedBaseWords
