module

public import FiniteTopologyR865FourRoofPendingLookupRows07
public import FiniteTopologyR865FourRoofOriginalRankedCover16275To16787

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C16275To16787
open RoutedIndex

theorem rows_eq : table.rows = RankedCover16275To16787.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover16275To16787.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C16275To16787

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
