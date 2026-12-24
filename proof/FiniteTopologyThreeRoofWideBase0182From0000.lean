module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10404To10416
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03925To03937
public import FiniteTopologyThreeMaskBase0182

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0182_0000 : List Rows := [[1536, 2040, 2040, 1920, 1920, 1920, 1920, 1536, 0, 0, 0], [1792, 2040, 2040, 1920, 1920, 1920, 1920, 1536, 0, 0, 0]]

theorem wide_0182_0000_routes : ∀ r ∈ wide_0182_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0182_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10407.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03929.first_cover)

theorem routed_0182 : Slice [0, 248, 248, 128, 128, 128, 128, 0] Routed.{u} :=
  slice_of_list Base0182.checked (ok := Routed.{u}) wide_0182_0000_routes

#print axioms wide_0182_0000_routes
#print axioms routed_0182
end FiniteTopology.ExposedUpBeats
