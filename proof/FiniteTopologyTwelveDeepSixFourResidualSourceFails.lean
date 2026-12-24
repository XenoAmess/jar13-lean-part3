module

public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyTwelveDeepSixFourResidualSourceExclusions
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyLSMarkedAtlasProfileCriterion
public import Std.Data.HashSet.Lemmas

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- The ordinary five-cover premise used by the original source guard. -/
abbrev FixedSmallCoverBank (q : Nat) (models : List Rows) : Prop :=
  ∀ {n : Nat} {r : Rows} (order : StrictOrder n r), r.length = n → r ∈ models →
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) q

def firstLayout15 : Rows := [1792, 2040, 2040, 1792, 0, 0, 0, 0, 0, 0, 0]
def firstLayout16 : Rows := [2040, 1792, 2040, 1792, 0, 0, 0, 0, 0, 0, 0]
def firstLayout17 : Rows := [2040, 2040, 1792, 1792, 0, 0, 0, 0, 0, 0, 0]

def firstLayoutKeys : List (Nat × Rows) := [
  (10, [768, 1016, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 768, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 1016, 768, 768, 0, 0, 0, 0, 0, 0]),
  (10, [896, 1016, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 896, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 1016, 896, 768, 0, 0, 0, 0, 0, 0]),
  (10, [896, 1016, 1016, 896, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 896, 1016, 896, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 1016, 896, 896, 0, 0, 0, 0, 0, 0]),
  (10, [904, 1008, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [904, 1016, 1008, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1008, 904, 1016, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1008, 1016, 904, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 904, 1008, 768, 0, 0, 0, 0, 0, 0]),
  (10, [1016, 1008, 904, 768, 0, 0, 0, 0, 0, 0]),
  (11, firstLayout15),
  (11, firstLayout16),
  (11, firstLayout17)
]

def firstLayoutCheck (n : Nat) (row : Rows) : Bool :=
  firstLayoutKeys.any (fun entry => entry.1 == n && entry.2 == row)

theorem firstLayoutCheck_eleven (row : Rows) :
    firstLayoutCheck 11 row =
      ((firstLayout15 == row) || (firstLayout16 == row) || (firstLayout17 == row)) := by
  simp [firstLayoutCheck, firstLayoutKeys, Bool.or_assoc]

theorem firstLayoutCheck_twelve (row : Rows) : firstLayoutCheck 12 row = false := rfl

theorem firstLayout15_archived_position :
    TwelveOrdinarySixResidualSourceExclusions.rows[4718]? = some firstLayout15 := by
  decide +kernel

private theorem excludes_firstLayout15 (order : StrictOrder 11 firstLayout15)
    (actual : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) : False :=
  TwelveOrdinarySixResidualSourceExclusions.excludes_deep_six order rfl (by decide)
    (List.mem_of_getElem? firstLayout15_archived_position) actual

private theorem excludes_by_firstLayoutRelabel {row : Rows} {permutation : List Nat}
    (order : StrictOrder 11 row)
    (checked : checkedPermutation 11 row firstLayout15 permutation = true)
    (actual : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) : False := by
  have reference : StrictOrder 11 firstLayout15 := orderCheck_sound (by decide +kernel)
  obtain ⟨iso⟩ := orderIso_of_checkedPermutation order reference checked
  exact excludes_firstLayout15 reference (actual.of_orderIso iso.symm)

theorem firstLayoutCheck_false {n : Nat} {row : Rows} (order : StrictOrder n row)
    (width : n = 11 ∨ n = 12)
    (actual : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) :
    firstLayoutCheck n row = false := by
  rcases width with eleven | twelve
  · subst n
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [firstLayoutCheck_eleven, Bool.or_eq_true, beq_iff_eq, or_assoc] at hit
    rcases hit with same | same | same
    · subst row
      exact excludes_firstLayout15 order actual
    · subst row
      exact excludes_by_firstLayoutRelabel (permutation := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]) order
        (by decide +kernel) actual
    · subst row
      exact excludes_by_firstLayoutRelabel (permutation := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]) order
        (by decide +kernel) actual
  · subst n
    exact firstLayoutCheck_twelve row

theorem small_contains_false {n : Nat} {row : Rows} {small : List Rows}
    (order : StrictOrder n row) (length : row.length = n)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) 6)
    (bank : FixedSmallCoverBank 5 small) :
    small.contains row = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact ordinary.2 5 (by decide) (bank order length (List.contains_iff_mem.mp hit))

def sourceHash : Std.HashSet Rows :=
  Std.HashSet.ofList TwelveOrdinarySixResidualSourceExclusions.rows

def sourceFails (n m k : Nat) (small : List Rows) (row : Rows) : Bool :=
  ((coreRejected n m k 6 row || firstLayoutCheck n row) || small.contains row) ||
    sourceHash.contains row

theorem sourceFails_false {n m k : Nat} {row : Rows} {small : List Rows}
    (order : StrictOrder n row) (width : n = 11 ∨ n = 12) (length : row.length = n)
    (sorted : minimaDegreeSorted n m row = true)
    (corePoint : CategoryOrder order)
    (connected : ∀ y, (comparabilitySetoid (CategoryOrder order)).r y corePoint)
    (clean : NoBeat (CategoryOrder order)) (peaks : (maxima (CategoryOrder order)).card = k)
    (depth : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2)
    (bank : FixedSmallCoverBank 5 small) :
    sourceFails n m k small row = false := by
  have noCore : coreRejected n m k 6 row = false :=
    coreValid order (by decide) sorted ((maxCount_eq order).trans peaks) clean corePoint connected depth.1
  have noFirst := firstLayoutCheck_false order width depth
  have noSmall := small_contains_false order length depth.1 bank
  have noTable : sourceHash.contains row = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have listed : row ∈ TwelveOrdinarySixResidualSourceExclusions.rows := by
      apply List.contains_iff_mem.mp
      simpa only [sourceHash, Std.HashSet.contains_ofList] using hit
    exact TwelveOrdinarySixResidualSourceExclusions.excludes_deep_six order length
      (Nat.zero_lt_of_lt corePoint.isLt) listed depth
  simp only [sourceFails, noCore, noFirst, noSmall, noTable, Bool.false_or]

#print axioms firstLayoutCheck_eleven
#print axioms firstLayoutCheck_twelve
#print axioms firstLayout15_archived_position
#print axioms firstLayoutCheck_false
#print axioms small_contains_false
#print axioms sourceFails_false

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
