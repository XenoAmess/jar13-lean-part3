module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09552To09564
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10164To10176
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10068To10080
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09840To09852
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03733To03745
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10116To10128
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03289To03301
public import FiniteTopologyThreeMaskBase0350

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0350_0000 : List Rows := [[1856, 2040, 2040, 768, 1920, 1920, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1280, 1920, 1920, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1280, 1920, 1920, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1536, 1920, 1920, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1536, 1920, 1920, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1792, 1920, 1920, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1792, 1920, 1920, 1536, 1536, 0, 0, 0]]

theorem wide_0350_0000_routes : ∀ r ∈ wide_0350_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0350_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09559.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10170.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10069.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09844.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03739.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10116.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03293.first_cover)

theorem routed_0350 : Slice [64, 248, 248, 0, 128, 128, 0, 0] Routed.{u} :=
  slice_of_list Base0350.checked (ok := Routed.{u}) wide_0350_0000_routes

#print axioms wide_0350_0000_routes
#print axioms routed_0350
end FiniteTopology.ExposedUpBeats
