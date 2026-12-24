module

public import FiniteTopologyR865FourRoofPendingLookupRows09
public import FiniteTopologyR865FourRoofOriginalRankedCover17611To17758

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C17611To17758
open RoutedIndex

theorem rows_eq : table.rows = RankedCover17611To17758.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover17611To17758.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C17611To17758

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
