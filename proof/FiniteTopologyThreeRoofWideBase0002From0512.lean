module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00005To00009
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00157To00169
public import FiniteTopologyR865ElevenRoofThreeMixedModel00011Terminal
public import FiniteTopologyR865ElevenRoofThreeMixedModel00009Terminal
public import FiniteTopologyR865ElevenRoofThreeMixedModel00000Terminal

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0002_0512 : List Rows := [[1792, 1792, 1536, 1536, 1536, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1536, 1536, 1792, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1536, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1536, 1792, 1536, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1536, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 768, 1280, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1280, 1280, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1280, 1536, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1280, 1792, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1536, 1280, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1536, 1536, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1536, 1792, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1792, 1536, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0]]

theorem wide_0002_0512_routes : ∀ r ∈ wide_0002_0512, Routed.{u} r := by
  intro r hm
  simp only [wide_0002_0512, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1792, 1792, 1536, 1536, 1536, 1920, 1920, 1536, 0, 0, 0], [1536, 1536, 1536, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00005.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1536, 1536, 1792, 1920, 1920, 1536, 0, 0, 0], [1536, 1536, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00161.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1536, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00160.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1536, 1792, 1536, 1920, 1920, 1536, 0, 0, 0], [1536, 1536, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [2, 4, 0, 1, 3, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00161.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1536, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011.denies_at_original_order)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00159.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00158.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1280, 1536, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], false, [4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00160.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1280, 1792, 1920, 1920, 1536, 0, 0, 0], [1792, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009.denies_at_original_order)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1536, 1280, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0], false, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00160.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1536, 1536, 1920, 1920, 1536, 0, 0, 0], [1536, 1536, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00161.first_cover)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1536, 1792, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011.denies_at_original_order)
  · exact routed_self (r := [1792, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0]) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009.denies_at_original_order)
  · exact routed_checked (link := ⟨[1792, 1792, 1792, 1792, 1536, 1920, 1920, 1536, 0, 0, 0], [1536, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0], false, [4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011.denies_at_original_order)
  · exact routed_self (r := [1792, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0]) (.mixedDenied FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000.denies_at_original_order)


#print axioms wide_0002_0512_routes
end FiniteTopology.ExposedUpBeats
