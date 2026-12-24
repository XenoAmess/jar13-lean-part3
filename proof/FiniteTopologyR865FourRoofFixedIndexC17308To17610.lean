module

public import FiniteTopologyR865FourRoofPendingLookupRows08
public import FiniteTopologyR865FourRoofOriginalRankedCover17308To17610

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C17308To17610
open RoutedIndex

theorem rows_eq : table.rows = RankedCover17308To17610.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover17308To17610.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C17308To17610

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
