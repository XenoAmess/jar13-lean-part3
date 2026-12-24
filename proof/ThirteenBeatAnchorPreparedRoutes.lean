module

public import ThirteenBeatAnchorKnownPairsScan
public import ThirteenOneBeatRouteWitness

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology WeakDeletionMaskedBeat

deriving instance DecidableEq for DownUpDescriptor

def knownProposals (r : Rows) (up down : List (Fin 12 × Fin 12)) (mark : Fin 12) :
    List DownUpDescriptor :=
  (descriptorsAtCached (upperMasks 12 r) (lowerMasks 12 r) mark).filter
    (prepareKnownPairs r up down mark)

def checkPreparedRoutes (r : Rows) (mark : Fin 12) (entries : List RouteWitness)
    (proposals : List DownUpDescriptor) : Bool :=
  let upper := upperMasks 12 r
  let lower := lowerMasks 12 r
  proposals.all fun d =>
    !bitPasses (appendNeighbourMasks upper d.below d.above)
      (appendNeighbourMasks lower d.above d.below) mark.castSucc ||
      (entries.map RouteWitness.key).contains (mark,appendDownUp 12 r d)

theorem checkPreparedRoutes_append (r : Rows) (mark : Fin 12) (entries : List RouteWitness)
    (a b : List DownUpDescriptor) :
    checkPreparedRoutes r mark entries (a ++ b) =
      (checkPreparedRoutes r mark entries a && checkPreparedRoutes r mark entries b) := by
  simp only [checkPreparedRoutes,List.all_append]

theorem checked_prepared_routes_sound {r raw : Rows} {mark : Fin 12} {entries : List RouteWitness}
    {up down : List (Fin 12 × Fin 12)} {proposals : List DownUpDescriptor}
    (upOk : upPairs r = up) (downOk : downPairs r = down)
    (known : knownProposals r up down mark = proposals)
    (checked : checkPreparedRoutes r mark entries proposals = true)
    (scan : raw ∈ prunedMarkedRows r mark) :
    ∃ entry ∈ entries, entry.mark = mark ∧ entry.raw = raw := by
  have bitScan := bit_scan_covers_pruned scan
  rw [← bitPrunedKnownPairs_eq mark upOk downOk] at bitScan
  obtain ⟨d,accepted,rfl⟩ := List.mem_map.mp bitScan
  obtain ⟨named,passed⟩ := List.mem_filter.mp accepted
  change d ∈ knownProposals r up down mark at named
  have inside : d ∈ proposals := known ▸ named
  have observed := List.all_eq_true.mp checked d inside
  simp only [passed,Bool.not_true,Bool.false_or] at observed
  obtain ⟨entry,listed,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp observed)
  exact ⟨entry,listed,congrArg Prod.fst same,congrArg Prod.snd same⟩

#print axioms checked_prepared_routes_sound

end ThirteenNoBeatLayout.OneBeatCore