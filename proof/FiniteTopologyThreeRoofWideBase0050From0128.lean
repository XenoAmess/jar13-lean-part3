module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00601To00613
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00697To00709
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00745To00757
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt05065To05077
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt05532To05544
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00313To00325
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00877To00889
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt01261To01273

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0050_0128 : List Rows := [[1792, 1808, 2016, 2032, 1280, 1792, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1792, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1792, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1792, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 768, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1280, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1280, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1280, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1280, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1792, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1792, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1792, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1792, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1792, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1792, 1792, 1792, 0, 0, 0]]

theorem wide_0050_0128_routes : ∀ r ∈ wide_0050_0128, Routed.{u} r := by
  intro r hm
  simp only [wide_0050_0128, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1280, 1792, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00605.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1280, 1792, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1536, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00701.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1280, 1792, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00756.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1280, 1792, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00756.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 768, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 768, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05076.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05539.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1280, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00319.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1280, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00605.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1280, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00605.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1536, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1280, 1536, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00319.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00321.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00607.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1536, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00607.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00888.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1792, 1280, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1280, 1280, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 7, 6, 5, 9, 8, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00605.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1792, 1536, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00607.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1792, 1536, 1792, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00888.first_cover)
  · exact routed_checked (link := ⟨[1792, 1808, 2016, 2032, 1536, 1792, 1792, 1536, 0, 0, 0], [1792, 1808, 2016, 2032, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00888.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart01271.first_cover)


#print axioms wide_0050_0128_routes
end FiniteTopology.ExposedUpBeats
