module

public import FiniteTopologyLSWeakDeletionCanonicalHintedMixedSliceChoices
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerMixedReplay
public import FiniteTopologyLSWeakDeletionSortedLayerHintedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerHintedLast

@[expose] public section

/-! Check the prescribed minima before testing lower-prefix canonicality. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure








/-- The minima gate requires only checking the zero rows, so run it before hashing
and testing layer-preserving permutations of the lower predecessor relation. -/
def canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) : Bool :=
  let width := k + m
  let n := width + b
  let bank := bankFromHints representatives hints
  representatives.all (orderCheckFast n) && allWithoutDownBeat width fun initial =>
    if initialMinima k initial = true ∧ mixedSliceFor initial = within ∧
        canonicalLowerCheck k m initial = true then
      let cache := commonCache initial
      let prepared := prepare k m initial
      scanFilteredLast cache b (upperChoices initial) []
        (prunedMixedLeaf width n direct bank prepared initial)
    else true

/-- The reordered filters preserve the checked Boolean result. -/
theorem canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst_eq
    (k m b : Nat) (direct : Rows → Bool) (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) :
    canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst k m b direct representatives hints within =
      canonicalHintedPrunedMixedSupportReplaySlice k m b direct representatives hints within := by
  simp only [canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst, canonicalHintedPrunedMixedSupportReplaySlice]
  congr 1
  apply congrArg (allWithoutDownBeat (k + m))
  funext initial
  by_cases minima : initialMinima k initial = true
  · simp [minima]
  · have failed := Bool.eq_false_iff.mpr minima
    by_cases chosen : mixedSliceFor initial = within ∧ canonicalLowerCheck k m initial = true
    · simp [failed, chosen]
    · simp [failed, chosen]

#print axioms canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst_eq
end FiniteTopology.SortedLayerCatalogue