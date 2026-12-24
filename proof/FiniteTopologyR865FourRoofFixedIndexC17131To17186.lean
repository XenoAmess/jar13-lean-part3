module

public import FiniteTopologyR865FourRoofPendingLookupRows08
public import FiniteTopologyR865FourRoofOriginalRankedCover17131To17186

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C17131To17186
open RoutedIndex

theorem rows_eq : table.rows = RankedCover17131To17186.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover17131To17186.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C17131To17186

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
