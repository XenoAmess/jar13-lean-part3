module

public import FiniteTopologyTwelveSevenIrreducibleRouteTransfer
public import FiniteTopologyTwelveSevenThreeArchivedRouteCompleteListSlice00

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
open IrreducibleRoutes

def matched00 : List Slot := [
  .candidate 0,
  .candidate 1,
  .candidate 2,
  .candidate 3,
  .candidate 4,
  .candidate 5,
  .candidate 6,
  .candidate 7,
  .candidate 8,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .targetThree,
  .candidate 9,
  .candidate 10,
  .candidate 11,
  .candidate 12,
  .candidate 13,
  .candidate 14,
  .candidate 15,
  .candidate 16,
  .candidate 17,
  .candidate 18,
  .candidate 19,
  .candidate 20,
  .candidate 21,
  .candidate 22,
  .candidate 23
]

theorem matched00_checked : fitted Slice00Routes matched00 = true := by
  decide +kernel

theorem matched00_covers : Covers Slice00Parents := by
  have coverage : checkRegrowthRoster Slice00Parents Slice00Routes = true := by
    simp only [Slice00Parents, checkRegrowthRoster_append, Slice00ParentChunk00_coverage, Slice00ParentChunk01_coverage, Slice00ParentChunk02_coverage, Slice00ParentChunk03_coverage, Slice00ParentChunk04_coverage, Slice00ParentChunk05_coverage, Slice00ParentChunk06_coverage, Slice00ParentChunk07_coverage, Slice00ParentChunk08_coverage, Slice00ParentChunk09_coverage, Bool.true_and]
  intro parent listed mark ins generated
  exact covers_of_fitted coverage Slice00_dispositions matched00_checked listed generated

#print axioms matched00_checked
#print axioms matched00_covers
end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
