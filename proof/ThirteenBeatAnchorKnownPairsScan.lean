module

public import ThirteenBeatAnchorBitScan

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology WeakDeletionMaskedBeat

def prepareKnownPairs (r : Rows) (up down : List (Fin 12 × Fin 12)) (mark : Fin 12) :
    DownUpDescriptor → Bool :=
  let ups := up.filter fun x => x.2 != mark
  let downs := down.filter fun x => x.2 != mark
  let allowUp := ups.all (fun x => labelLe r x.1 mark && !(labelLe r x.2 mark))
  let allowDown := downs.all (fun x => labelLe r mark x.1 && !(labelLe r mark x.2))
  fun d => if d.below.testBit mark then allowUp && downs.all (blockedByIncidence d.above)
    else allowDown && ups.all (blockedByIncidence d.below)

def bitPrunedKnownPairs (r : Rows) (up down : List (Fin 12 × Fin 12)) (mark : Fin 12) : List Rows :=
  let upper := upperMasks 12 r
  let lower := lowerMasks 12 r
  let proposed := (descriptorsAtCached upper lower mark).filter (prepareKnownPairs r up down mark)
  (proposed.filter fun d => bitPasses (appendNeighbourMasks upper d.below d.above)
    (appendNeighbourMasks lower d.above d.below) mark.castSucc).map (appendDownUp 12 r)

theorem bitPrunedKnownPairs_eq {r : Rows} {up down : List (Fin 12 × Fin 12)} (mark : Fin 12)
    (upChecked : upPairs r = up) (downChecked : downPairs r = down) :
    bitPrunedKnownPairs r up down mark = bitPrunedRows r mark := by
  subst up
  subst down
  rfl

#print axioms bitPrunedKnownPairs_eq

end ThirteenNoBeatLayout.OneBeatCore