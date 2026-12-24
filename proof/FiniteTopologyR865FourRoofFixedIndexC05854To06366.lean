module

public import FiniteTopologyR865FourRoofPendingLookupRows00
public import FiniteTopologyR865FourRoofOriginalRankedCover05854To06366

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C05854To06366
open RoutedIndex

theorem rows_eq : table.rows = RankedCover05854To06366.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover05854To06366.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C05854To06366

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
