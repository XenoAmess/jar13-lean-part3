module

public import FiniteTopologyR865FourRoofPendingLookupRows04
public import FiniteTopologyR865FourRoofOriginalRankedCover11155To11667

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C11155To11667
open RoutedIndex

theorem rows_eq : table.rows = RankedCover11155To11667.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover11155To11667.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C11155To11667

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
