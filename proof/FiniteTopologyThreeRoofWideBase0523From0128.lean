module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07020To07032
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt01993To02005
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02341To02353
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02449To02461
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02809To02821

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0523_0128 : List Rows := [[1920, 2040, 2040, 1792, 1792, 1280, 1280, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1280, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1280, 1792, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1536, 1280, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1536, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1536, 1792, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1792, 1280, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1792, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1792, 1792, 1536, 0, 0, 0]]

theorem wide_0523_0128_routes : ∀ r ∈ wide_0523_0128, Routed.{u} r := by
  intro r hm
  simp only [wide_0523_0128, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07025.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1280, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1536, 1792, 1792, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart01999.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1280, 1792, 1536, 0, 0, 0], [1920, 2040, 2040, 1792, 1792, 1792, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02346.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1536, 1280, 1536, 0, 0, 0], [1920, 2040, 2040, 1536, 1792, 1792, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart01999.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1536, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1536, 1536, 1792, 1792, 1536, 0, 0, 0], false, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02003.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1536, 1792, 1536, 0, 0, 0], [1920, 2040, 2040, 1536, 1792, 1792, 1792, 1536, 0, 0, 0], false, [0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02454.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02346.first_cover)
  · exact routed_checked (link := ⟨[1920, 2040, 2040, 1792, 1792, 1792, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 1536, 1792, 1792, 1792, 1536, 0, 0, 0], false, [0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02454.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02812.first_cover)


#print axioms wide_0523_0128_routes
end FiniteTopology.ExposedUpBeats
