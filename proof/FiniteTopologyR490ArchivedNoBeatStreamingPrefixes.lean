module

public import FiniteTopologyR490NoBeatDirectDegreePruning

@[expose] public section

namespace FiniteTopology.R490FloorChecks.DirectPrefix

open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def allTopMasks (choices : List Nat) : Nat → (List Nat → Bool) → Bool
  | 0, test => test []
  | k+1, test => choices.all fun first =>
    allTopMasks (choices.filter fun y => decide (first ≤ y)) k (fun rest => test (first :: rest))

private theorem sameTopMasks (choices : List Nat) (k : Nat) (test : List Nat → Bool) :
    allTopMasks choices k test = (listsNondecreasing choices k).all test := by
  induction k generalizing choices test with
  | zero => simp [allTopMasks, listsNondecreasing]
  | succ k ih => simp [allTopMasks, listsNondecreasing, List.all_flatMap, List.all_map, ih, Function.comp_def]

def prefixCheck (n m k a : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  allTopMasks (nextMasks base) k fun top =>
    noBeatCheck n m k a sources targets (rowsFromLower (n+1) (base ++ top))

theorem checks_from_prefixes {n m t k a : Nat} {sources targets : List Rows}
    (size : m+t+k = n+1)
    (test : (prefixes m t).toArray.all (prefixCheck n m k a sources targets) = true) :
    (layouts m t k).all (noBeatCheck n m k a sources targets) = true := by
  apply List.all_eq_true.mpr
  intro r member
  obtain ⟨base, found, fromBase⟩ := List.mem_flatMap.mp member
  obtain ⟨tops, comesFrom, rfl⟩ := List.mem_map.mp fromBase
  have tests : (prefixes m t).all (prefixCheck n m k a sources targets) = true := by
    simpa using test
  have rowTest := List.all_eq_true.mp tests base found
  unfold prefixCheck at rowTest
  rw [sameTopMasks] at rowTest
  rw [size]
  exact List.all_eq_true.mp rowTest tops comesFrom

def prefixCheckFast (n m k a : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  allTopMasks (nextMasks base) k fun top =>
    noBeatCheckFast n m k a sources targets (rowsFromLowerFast (n+1) (base ++ top))

theorem checks_from_fast_prefixes {n m t k a : Nat} {sources targets : List Rows}
    (size : m+t+k = n+1)
    (test : (prefixes m t).toArray.all (prefixCheckFast n m k a sources targets) = true) :
    (layouts m t k).all (noBeatCheck n m k a sources targets) = true := by
  apply List.all_eq_true.mpr
  intro r member
  obtain ⟨base, found, fromBase⟩ := List.mem_flatMap.mp member
  obtain ⟨tops, comesFrom, rfl⟩ := List.mem_map.mp fromBase
  have tests : (prefixes m t).all (prefixCheckFast n m k a sources targets) = true := by
    simpa using test
  have rowTest := List.all_eq_true.mp tests base found
  simp only [prefixCheckFast, noBeatCheckFast_eq, rowsFromLowerFast_eq] at rowTest
  rw [sameTopMasks] at rowTest
  rw [size]
  exact List.all_eq_true.mp rowTest tops comesFrom


theorem prefixCheck_eq_list (n m k a : Nat) (sources targets : List Rows) (base : List Nat) :
    prefixCheck n m k a sources targets base =
      (listsNondecreasing (nextMasks base) k).all
        (fun tops => noBeatCheck n m k a sources targets (rowsFromLower (n+1) (base ++ tops))) := by
  exact sameTopMasks _ _ _

theorem prefixCheckFast_eq_list (n m k a : Nat) (sources targets : List Rows) (base : List Nat) :
    prefixCheckFast n m k a sources targets base =
      (listsNondecreasing (nextMasks base) k).all
        (fun tops => noBeatCheckFast n m k a sources targets (rowsFromLowerFast (n+1) (base ++ tops))) := by
  exact sameTopMasks _ _ _

theorem prefixCheck_of_pruned {n m k a : Nat} {sources targets : List Rows}
    {base : List Nat} (minima : m ≤ n+1) (width : base.length + k = n+1)
    (checked : noBeatDirectPruned n m k a sources targets k base (nextMasks base) = true) :
    prefixCheck n m k a sources targets base = true := by
  have result := allNoBeatDirect_of_pruned k minima width checked
  rw [prefixCheck_eq_list, ← lightTops_eq]
  apply List.all_eq_true.mpr
  intro tops listed
  have good := List.all_eq_true.mp result tops listed
  rw [lightNoBeatCheck_eq, lightRowsFromLower_eq] at good
  exact good

theorem prefixCheckFast_of_pruned {n m k a : Nat} {sources targets : List Rows}
    {base : List Nat} (minima : m ≤ n+1) (width : base.length + k = n+1)
    (checked : noBeatDirectPruned n m k a sources targets k base (nextMasks base) = true) :
    prefixCheckFast n m k a sources targets base = true := by
  have result := allNoBeatDirect_of_pruned k minima width checked
  rw [prefixCheckFast_eq_list, ← lightTops_eq]
  apply List.all_eq_true.mpr
  intro tops listed
  have good := List.all_eq_true.mp result tops listed
  rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq] at good
  exact good

#print axioms checks_from_prefixes
#print axioms checks_from_fast_prefixes
#print axioms prefixCheck_of_pruned
#print axioms prefixCheckFast_of_pruned

end FiniteTopology.R490FloorChecks.DirectPrefix
