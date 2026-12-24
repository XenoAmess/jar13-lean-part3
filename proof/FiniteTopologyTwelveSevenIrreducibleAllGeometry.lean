module

public import FiniteTopologyTwelveSevenIrreducibleGeometryFirst

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace FiniteTopology.MarkedOrder.TwelveSevenShallowRealization
open TwelveOrdinarySevenBeatfulFirstEndPoints

def both (p : Pair) := p.1.positive && p.2.positive
def groupFour := representatives.take 15
def groupFive := (representatives.drop 15).take 38
def good (p : Pair) := shapeCheck p && eulerCheck p

theorem all_deletions : representatives.all deletionCheck = true := by decide +kernel

theorem four_geometry : (groupFour.filter both).all good = true := by
  have tail : ((representatives.drop 1).take 14).all good = true := by decide +kernel
  exact Bool.and_eq_true_iff.mpr ⟨show good (representatives[0]'(by decide)) = true from
    (Bool.and_eq_true_iff.mp first_geometric).1, tail⟩

theorem five_geometry : (groupFive.filter both).all good = true := by
  decide +kernel

#print axioms all_deletions
#print axioms four_geometry
#print axioms five_geometry
end FiniteTopology.MarkedOrder.TwelveSevenShallowRealization
