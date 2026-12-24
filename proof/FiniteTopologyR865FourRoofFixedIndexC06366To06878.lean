module

public import FiniteTopologyR865FourRoofPendingLookupRows00
public import FiniteTopologyR865FourRoofOriginalRankedCover06366To06878

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C06366To06878
open RoutedIndex

theorem rows_eq : table.rows = RankedCover06366To06878.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover06366To06878.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C06366To06878

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
