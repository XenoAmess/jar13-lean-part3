module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08304To08316
public import FiniteTopologyThreeMaximalRoutedAppend
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08844To08856
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07404To07416
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02149To02161

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0188_0128 : List Rows := [[1800, 2032, 2040, 1536, 1792, 1536, 1280, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1536, 1536, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1536, 1536, 1792, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1536, 1792, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1536, 1792, 1792, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1792, 1280, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1792, 1536, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1792, 1536, 1792, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1792, 1792, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1792, 1792, 1792, 0, 0, 0]]

theorem wide_0188_0128_routes : ∀ r ∈ wide_0188_0128, Routed.{u} r := by
  intro r hm
  simp only [wide_0188_0128, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1536, 1280, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1280, 1280, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 7, 6, 4, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08314.first_cover)
  · exact routed_original_132 [1800, 2032, 2040, 1536, 1792, 1536, 1536, 1536, 0, 0, 0] (by decide +kernel)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1536, 1536, 1792, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08846.first_cover)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1536, 1792, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08846.first_cover)
  · exact routed_original_000 [1800, 2032, 2040, 1536, 1792, 1536, 1792, 1792, 0, 0, 0] (by decide +kernel)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1792, 1280, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1280, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 7, 6, 4, 5, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07410.first_cover)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1792, 1536, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08846.first_cover)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1792, 1536, 1792, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1792, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02160.first_cover)
  · exact routed_checked (link := ⟨[1800, 2032, 2040, 1536, 1792, 1792, 1792, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1792, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02160.first_cover)
  · exact routed_original_000 [1800, 2032, 2040, 1536, 1792, 1792, 1792, 1792, 0, 0, 0] (by decide +kernel)


#print axioms wide_0188_0128_routes
end FiniteTopology.ExposedUpBeats
