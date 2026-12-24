module

public import FiniteTopologyTwelveSevenIrreducibleDeletion

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace FiniteTopology.MarkedOrder.TwelveSevenShallowRealization
open TwelveOrdinarySevenBeatfulFirstEndPoints

def eulerCheck (pair : Pair) : Bool :=
  decide (orderEuler 12 pair.1.row ≠ 1) && decide (orderEuler 11 pair.2.row ≠ 1)

theorem first_geometric : (representatives.take 1).all (fun p => shapeCheck p && eulerCheck p) = true := by
  decide +kernel

#print axioms first_geometric
end FiniteTopology.MarkedOrder.TwelveSevenShallowRealization
