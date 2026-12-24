module

public import FiniteTopologyR865FourRoofPendingLookupRows03
public import FiniteTopologyR865FourRoofOriginalRankedCover10131To10643

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C10131To10643
open RoutedIndex

theorem rows_eq : table.rows = RankedCover10131To10643.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover10131To10643.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C10131To10643

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
