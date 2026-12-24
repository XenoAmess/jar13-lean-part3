module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10224To10236
public import FiniteTopologyThreeMaskBase0343

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0343_0000 : List Rows := [[1856, 2000, 2016, 2032, 1920, 1728, 1536, 1536, 0, 0, 0]]

theorem wide_0343_0000_routes : ∀ r ∈ wide_0343_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0343_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10229.first_cover)

theorem routed_0343 : Slice [64, 208, 224, 240, 128, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0343.checked (ok := Routed.{u}) wide_0343_0000_routes

#print axioms wide_0343_0000_routes
#print axioms routed_0343
end FiniteTopology.ExposedUpBeats
