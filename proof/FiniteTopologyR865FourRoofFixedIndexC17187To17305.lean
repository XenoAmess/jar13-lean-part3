module

public import FiniteTopologyR865FourRoofPendingLookupRows08
public import FiniteTopologyR865FourRoofOriginalRankedCover17187To17305

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C17187To17305
open RoutedIndex

theorem rows_eq : table.rows = RankedCover17187To17305.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover17187To17305.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C17187To17305

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
