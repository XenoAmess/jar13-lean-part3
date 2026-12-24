module

public import FiniteTopologyR865FourRoofPendingLookupRows06
public import FiniteTopologyR865FourRoofOriginalRankedCover14739To15251

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C14739To15251
open RoutedIndex

theorem rows_eq : table.rows = RankedCover14739To15251.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover14739To15251.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C14739To15251

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
