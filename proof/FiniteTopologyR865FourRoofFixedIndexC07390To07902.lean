module

public import FiniteTopologyR865FourRoofPendingLookupRows01
public import FiniteTopologyR865FourRoofOriginalRankedCover07390To07902

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C07390To07902
open RoutedIndex

theorem rows_eq : table.rows = RankedCover07390To07902.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover07390To07902.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C07390To07902

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
