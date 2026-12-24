module

public import FiniteTopologyR865FourRoofPendingLookupRows05
public import FiniteTopologyR865FourRoofOriginalRankedCover13203To13715

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.C13203To13715
open RoutedIndex

theorem rows_eq : table.rows = RankedCover13203To13715.models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact RankedCover13203To13715.complete
#print axioms rows_eq
#print axioms sound
end FixedRows.C13203To13715

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
