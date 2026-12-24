module

public import FiniteTopologyR865FourRoofPendingLookupRows01
public import FiniteTopologyR865FourRoofOriginalRankedCover07902To08414

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C07902To08414
open RoutedIndex

theorem rows_eq : table.rows = RankedCover07902To08414.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover07902To08414.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C07902To08414

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
