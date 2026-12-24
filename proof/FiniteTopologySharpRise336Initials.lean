module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336

open Topology ObstructionStructure SortedLayerCatalogue

universe u

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def expectedInitials : List Rows := [
  [0, 0, 0, 3, 5, 6],
  [0, 0, 0, 5, 5, 6],
  [0, 0, 0, 5, 6, 6],
  [0, 0, 0, 5, 6, 7],
  [0, 0, 0, 5, 6, 15],
  [0, 0, 0, 5, 6, 23],
  [0, 0, 0, 5, 6, 31],
  [0, 0, 0, 5, 7, 6],
  [0, 0, 0, 5, 15, 6],
  [0, 0, 0, 6, 5, 6],
  [0, 0, 0, 6, 6, 6],
  [0, 0, 0, 6, 6, 7],
  [0, 0, 0, 6, 6, 15],
  [0, 0, 0, 6, 6, 23],
  [0, 0, 0, 6, 6, 30],
  [0, 0, 0, 6, 6, 31],
  [0, 0, 0, 6, 7, 6],
  [0, 0, 0, 6, 7, 7],
  [0, 0, 0, 6, 7, 15],
  [0, 0, 0, 6, 7, 31],
  [0, 0, 0, 6, 15, 6],
  [0, 0, 0, 6, 15, 7],
  [0, 0, 0, 6, 15, 15],
  [0, 0, 0, 7, 5, 6],
  [0, 0, 0, 7, 6, 6],
  [0, 0, 0, 7, 6, 7],
  [0, 0, 0, 7, 6, 23],
  [0, 0, 0, 7, 6, 31],
  [0, 0, 0, 7, 7, 6],
  [0, 0, 0, 7, 7, 7],
  [0, 0, 0, 7, 7, 31]
]

theorem checked_initials : filteredPrunedSupportInitials 3 3 = expectedInitials := by
  decide +kernel

#print axioms checked_initials

end FiniteTopology.HighTarget.Shape336
