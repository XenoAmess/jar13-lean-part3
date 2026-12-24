module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

/-- Candidate next masks and the already fixed prefix, in reverse order. -/
structure FilteredScanState where
  available : Rows
  reversePrefix : Rows
  deriving DecidableEq

/-- The exact states after fixing the requested number of maximal masks. -/
def filteredScanPrefixes (cache : Array Bool) : Nat → FilteredScanState → List FilteredScanState
  | 0, state => [state]
  | depth + 1, state => state.available.flatMap fun next =>
    filteredScanPrefixes cache depth
      ⟨state.available.filter fun mask => decide (next ≤ mask) && compatible cache next mask,
        next :: state.reversePrefix⟩

theorem scanFiltered_partition (cache : Array Bool) (fixedCount tail : Nat)
    (state : FilteredScanState) (test : Rows → Bool) :
    scanFiltered cache (fixedCount + tail) state.available state.reversePrefix test =
      (filteredScanPrefixes cache fixedCount state).all (fun localState =>
        scanFiltered cache tail localState.available localState.reversePrefix test) := by
  induction fixedCount generalizing state with
  | zero => simp [filteredScanPrefixes]
  | succ depth ih =>
    simp only [Nat.succ_add, filteredScanPrefixes, scanFiltered, List.all_flatMap]
    congr 1
    funext next
    exact ih ⟨state.available.filter (fun mask => decide (next ≤ mask) && compatible cache next mask),
      next :: state.reversePrefix⟩

def filteredBlockStates (depth : Nat) (initial : Rows) : List FilteredScanState :=
  filteredScanPrefixes (commonCache initial) depth ⟨upperChoices initial, []⟩

def filteredBlockTailCheck (k m b tail : Nat) (bank : RelabelBank)
    (initial : Rows) (state : FilteredScanState) : Bool :=
  scanFiltered (commonCache initial) tail state.available state.reversePrefix
    (doubleSupportLeaf (k + m) (k + m + b) bank (prepare k m initial) initial)


/-- Reuse an independently checked cache across all prefixes of one lower block. -/
def filteredBlockTailCheckUsingCache (k m b tail : Nat) (bank : RelabelBank)
    (initial : Rows) (cache : Array Bool) (state : FilteredScanState) : Bool :=
  scanFiltered cache tail state.available state.reversePrefix
    (doubleSupportLeaf (k + m) (k + m + b) bank (prepare k m initial) initial)

theorem filteredBlockTailCheck_from_cache {k m b tail : Nat} {bank : RelabelBank}
    {initial : Rows} {cache : Array Bool} {state : FilteredScanState}
    (exactCache : commonCache initial = cache)
    (checked : filteredBlockTailCheckUsingCache k m b tail bank initial cache state = true) :
    filteredBlockTailCheck k m b tail bank initial state = true := by
  simpa only [filteredBlockTailCheck, filteredBlockTailCheckUsingCache, exactCache] using checked

/-- Checked disjoint prefixes compose back into the full upper scan. -/
theorem filteredBlock_of_checkedStates {k m fixedCount tail : Nat}
    {bank : RelabelBank} {initial : Rows}
    (checked : (filteredBlockStates fixedCount initial).all
      (filteredBlockTailCheck k m (fixedCount + tail) tail bank initial) = true) :
    filteredPrunedSupportLowerBlock k m (fixedCount + tail) bank initial = true := by
  unfold filteredPrunedSupportLowerBlock
  exact (scanFiltered_partition (commonCache initial) fixedCount tail
    ⟨upperChoices initial, []⟩ (doubleSupportLeaf (k + m) (k + m + (fixedCount + tail))
      bank (prepare k m initial) initial)).trans checked

#print axioms filteredBlock_of_checkedStates

end FiniteTopology.SortedLayerCatalogue

