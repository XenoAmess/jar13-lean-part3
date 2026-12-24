module

public import FiniteTopologyR865FourRoofPendingLookupRows03
public import FiniteTopologyR865FourRoofOriginalRankedCover09619To10131

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C09619To10131
open RoutedIndex

theorem rows_eq : table.rows = RankedCover09619To10131.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover09619To10131.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C09619To10131

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
