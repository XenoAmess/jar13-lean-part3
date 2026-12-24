module

public import FiniteTopologyR865FourRoofPendingLookupRows02
public import FiniteTopologyR865FourRoofOriginalRankedCover08687To09106

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C08687To09106
open RoutedIndex

theorem rows_eq : table.rows = RankedCover08687To09106.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover08687To09106.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C08687To09106

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
