module

public import ThirteenBeatAnchorPrefilter
public import ThirteenOneBeatCachedScanner

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology WeakDeletionMaskedBeat

def prepareInsertionCheck (r : Rows) (mark : Fin 12) : DownUpDescriptor → Bool :=
  let ups := (upPairs r).filter fun x => x.2 != mark
  let downs := (downPairs r).filter fun x => x.2 != mark
  let allowUp := ups.all (fun x => labelLe r x.1 mark && !(labelLe r x.2 mark))
  let allowDown := downs.all (fun x => labelLe r mark x.1 && !(labelLe r mark x.2))
  fun d => if d.below.testBit mark then
    allowUp && downs.all (blockedByIncidence d.above)
  else allowDown && ups.all (blockedByIncidence d.below)

theorem prepareInsertionCheck_eq (r : Rows) (mark : Fin 12) (d : DownUpDescriptor) :
    prepareInsertionCheck r mark d = permittedInsertion r mark d := rfl

def prunedMarkedRows (old : Rows) (mark : Fin 12) : List Rows :=
  let upper := upperMasks 12 old
  let lower := lowerMasks 12 old
  let proposed := (descriptorsAtCached upper lower mark).filter (prepareInsertionCheck old mark)
  (proposed.filter fun d =>
    let u := appendNeighbourMasks upper d.below d.above
    let l := appendNeighbourMasks lower d.above d.below
    maskedWeak u l mark.castSucc && !maskedBeat u l (fullMask 13) mark.castSucc &&
      decide (separatedBeatsAbsent (appendDownUp 12 old d) mark.castSucc)).map (appendDownUp 12 old)

theorem pruned_scan_contains_exact_source {old : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (named : d ∈ descriptorsAt old mark) (passed : permittedInsertion old mark d = true)
    (profile : passesWeakAnchorFilter (appendDownUp 12 old d) mark.castSucc = true) :
    appendDownUp 12 old d ∈ prunedMarkedRows old mark := by
  apply List.mem_map.mpr
  refine ⟨d,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
  · rwa [descriptorsAtCached_eq]
  · rwa [prepareInsertionCheck_eq]
  · rw [append_upper_masks,append_lower_masks]
    exact profile

#print axioms pruned_scan_contains_exact_source

end ThirteenNoBeatLayout.OneBeatCore
