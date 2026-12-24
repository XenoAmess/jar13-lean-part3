module

public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

/-- Use only the direct candidate. An absent hint contributes no conclusion. -/
def matchDirectByMasks (n : Nat) (bank : RelabelBank) (upper above : Rows) : Bool :=
  match bank.direct.find? (packUpperKey upper) with
  | none => false
  | some candidate =>
    match bank.target? candidate.representative with
    | none => false
    | some row => rowRelabelingCheckByMasks435 n above row candidate.permutation

theorem matchPrepared_of_direct {n : Nat} {bank : RelabelBank} {lower : RelabelLower}
    {upper above : Rows} (checked : matchDirectByMasks n bank upper above = true) :
    matchPrepared n bank lower upper above = true := by
  cases selected : bank.direct.find? (packUpperKey upper) with
  | none => simp [matchDirectByMasks, selected] at checked
  | some candidate =>
    cases found : bank.target? candidate.representative with
    | none => simp [matchDirectByMasks, selected, found] at checked
    | some target =>
      simp only [matchDirectByMasks, selected, found, rowRelabelingCheckByMasks435_eq] at checked
      simpa only [matchPrepared, relabelTransition, selected, found, rowRelabelingCheckFast_eq] using checked

theorem scanFiltered_of_implication {cache : Array Bool} {n : Nat} {options prior : Rows}
    {first second : Rows → Bool} (infer : ∀ rows, first rows = true → second rows = true)
    (checked : scanFiltered cache n options prior first = true) :
    scanFiltered cache n options prior second = true := by
  induction n generalizing options prior with
  | zero => exact infer _ checked
  | succ n ih =>
    simp only [scanFiltered] at checked ⊢
    exact List.all_eq_true.mpr fun next present => ih (List.all_eq_true.mp checked next present)

/-- At a fully covered leaf, check the certified relabelling before attempting
the independent up beat exclusion. -/
def filteredBlockTailCheckDirect (width n tail : Nat) (bank : RelabelBank)
    (initial : Rows) (cache : Array Bool) (state : FilteredScanState) : Bool :=
  scanWithTwiceCoverage cache width (fun upper =>
    let above := transposeRows (initial ++ upper)
    matchDirectByMasks n bank upper above || !(noPrincipalUpper n above))
    tail state.available state.reversePrefix (state.reversePrefix.reverse.foldl addCoverage (0, 0))

theorem filteredBlockTailCheck_from_direct {k m b tail : Nat} {bank : RelabelBank}
    {initial : Rows} {cache : Array Bool} {state : FilteredScanState}
    (exactCache : commonCache initial = cache)
    (checked : filteredBlockTailCheckDirect (k+m) (k+m+b) tail bank initial cache state = true) :
    filteredBlockTailCheck k m b tail bank initial state = true := by
  apply filteredBlockTailCheck_from_cache exactCache
  unfold filteredBlockTailCheckDirect at checked
  rw [scanWithTwiceCoverage_eq] at checked
  unfold filteredBlockTailCheckUsingCache
  refine scanFiltered_of_implication (fun upper accepted => ?_) checked
  unfold doubleSupportLeaf
  rcases Bool.or_eq_true_iff.mp accepted with lacked | terminal
  · exact Bool.or_eq_true_iff.mpr (.inl lacked)
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    rcases Bool.or_eq_true_iff.mp terminal with relabelled | principled
    · exact Bool.or_eq_true_iff.mpr (.inr (matchPrepared_of_direct relabelled))
    · exact Bool.or_eq_true_iff.mpr (.inl principled)

#print axioms filteredBlockTailCheck_from_direct

end FiniteTopology.SortedLayerCatalogue
