module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09648To09660
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09912To09924
public import FiniteTopologyThreeMaskBase0352

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0352_0000 : List Rows := [[1856, 2040, 2040, 1856, 1920, 1920, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1856, 1920, 1920, 1536, 1536, 0, 0, 0]]

theorem wide_0352_0000_routes : ∀ r ∈ wide_0352_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0352_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09657.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09917.first_cover)

theorem routed_0352 : Slice [64, 248, 248, 64, 128, 128, 0, 0] Routed.{u} :=
  slice_of_list Base0352.checked (ok := Routed.{u}) wide_0352_0000_routes

#print axioms wide_0352_0000_routes
#print axioms routed_0352
end FiniteTopology.ExposedUpBeats
