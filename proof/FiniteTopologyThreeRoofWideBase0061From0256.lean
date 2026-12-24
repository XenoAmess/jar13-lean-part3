module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08316To08328
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03517To03529
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03409To03421
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03325To03337
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03877To03889

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0061_0256 : List Rows := [[1792, 1840, 1984, 2032, 1792, 1536, 1536, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1536, 1792, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1536, 1792, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1792, 1280, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1792, 1536, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1792, 1536, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1792, 1792, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1792, 1792, 1792, 1792, 0, 0, 0]]

theorem wide_0061_0256_routes : ∀ r ∈ wide_0061_0256, Routed.{u} r := by
  intro r hm
  simp only [wide_0061_0256, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1536, 1536, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1792, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08317.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1536, 1792, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1792, 1536, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08317.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1536, 1792, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1792, 1792, 1792, 0, 0, 0], false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03528.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1792, 1280, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1280, 1536, 1792, 1792, 0, 0, 0], false, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03411.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1792, 1536, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1536, 1792, 1792, 0, 0, 0], false, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03331.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1792, 1536, 1792, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1792, 1792, 1792, 0, 0, 0], false, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03528.first_cover)
  · exact routed_checked (link := ⟨[1792, 1840, 1984, 2032, 1792, 1792, 1792, 1536, 0, 0, 0], [1792, 1840, 1984, 2032, 1536, 1792, 1792, 1792, 0, 0, 0], false, [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03528.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03877.first_cover)


#print axioms wide_0061_0256_routes
end FiniteTopology.ExposedUpBeats
