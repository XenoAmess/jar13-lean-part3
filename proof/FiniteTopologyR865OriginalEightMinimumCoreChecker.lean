module

public import FiniteTopologyLSWeakDeletionCompressedCore
public import FiniteTopologyLSWeakDeletionMaskedCore
public import FiniteTopologyLSWeakDeletionCachedBeatRows
public import FiniteTopologyR865OriginalEightMinimumCoreRepresentatives
public import FiniteTopologyR865OriginalEightMinimumDepthTargets

@[expose] public section

namespace FiniteTopology.WeakTwoOrdinaryEightMinimumCore

open WeakDeletionMaskedBeat WeakDeletionGreedyPath
open KTwoEightBeatRepresentatives

def checkMarkedRow (rows : Rows) : Bool :=
  let up := upperMasks 13 rows
  let down := lowerMasks 13 rows
  let active := fullMask 13
  (List.finRange 13).all fun mark =>
    if maskedBeat up down active mark || !maskedWeak up down mark then
      true
    else
      let core := fastCoreAfterDeletion up down mark
      heightCheck rows core || targetKeys.contains (compressedRows rows core)

def prototypeCheck (i : Nat) : Bool :=
  (cachedBeatRows 11 (representatives[i]?.getD [])).all fun mid =>
    (cachedBeatRows 12 mid).all checkMarkedRow

end FiniteTopology.WeakTwoOrdinaryEightMinimumCore

#print axioms FiniteTopology.WeakTwoOrdinaryEightMinimumCore.prototypeCheck
