module

public import FiniteTopologyR865OriginalEightTallRootGate
public import FiniteTopologyR865OriginalEightTallDepthSemantics
public import FiniteTopologyR865OriginalEightTallBoundarySource0Bank
public import FiniteTopologyR865OriginalEightTallBoundaryTarget0Bank
public import ThirteenNoBeatLayoutReindex

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

def observedNoBeatCheck (row : Rows) : Bool :=
  rootGate 13 row || (keys sourceRelabel0).contains row || allMarkedGraphOrCover 13 (keys targetRelabel0) row

def checkObserved (a b : Nat) (entry : List Nat × List (Fin 13)) : Bool :=
  observedNoBeatCheck (ThirteenNoBeatLayout.orderedRows a b entry.1)

end FiniteTopology.WeakTwoThirteenEightTallBoundary
