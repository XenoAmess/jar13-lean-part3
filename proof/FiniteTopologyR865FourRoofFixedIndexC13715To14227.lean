module

public import FiniteTopologyR865FourRoofPendingLookupRows05
public import FiniteTopologyR865FourRoofOriginalRankedCover13715To14227

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C13715To14227
open RoutedIndex

theorem rows_eq : table.rows = RankedCover13715To14227.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover13715To14227.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C13715To14227

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
