module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04105To04117
public import FiniteTopologyThreeMaskBase0816

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0816_0000 : List Rows := [[2000, 2000, 2016, 2016, 1728, 1728, 1536, 1536, 0, 0, 0]]

theorem wide_0816_0000_routes : ∀ r ∈ wide_0816_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0816_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04106.first_cover)

theorem routed_0816 : Slice [208, 208, 224, 224, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0816.checked (ok := Routed.{u}) wide_0816_0000_routes

#print axioms wide_0816_0000_routes
#print axioms routed_0816
end FiniteTopology.ExposedUpBeats
