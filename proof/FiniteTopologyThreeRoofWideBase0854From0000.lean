module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10128To10140
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10164To10176
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09432To09444
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09564To09576
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10032To10044
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10260To10272
public import FiniteTopologyThreeMaskBase0854

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0854_0000 : List Rows := [[2008, 2024, 2032, 768, 1856, 1920, 1280, 1536, 0, 0, 0], [2008, 2024, 2032, 1280, 1856, 1920, 1280, 1536, 0, 0, 0], [2008, 2024, 2032, 1280, 1856, 1920, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1536, 1856, 1920, 1280, 1536, 0, 0, 0], [2008, 2024, 2032, 1536, 1856, 1920, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1792, 1856, 1920, 1280, 1536, 0, 0, 0], [2008, 2024, 2032, 1792, 1856, 1920, 1536, 1536, 0, 0, 0]]

theorem wide_0854_0000_routes : ∀ r ∈ wide_0854_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0854_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10133.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1280, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 768, 1856, 1920, 1280, 1536, 0, 0, 0], true, [9, 8, 10, 3, 7, 6, 5, 4, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10174.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1280, 1856, 1920, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 768, 1856, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 3, 6, 7, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09440.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1536, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 768, 1856, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 3, 6, 7, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10174.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1536, 1856, 1920, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 768, 1856, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 3, 6, 7, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09572.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10032.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10266.first_cover)

theorem routed_0854 : Slice [216, 232, 240, 0, 64, 128, 0, 0] Routed.{u} :=
  slice_of_list Base0854.checked (ok := Routed.{u}) wide_0854_0000_routes

#print axioms wide_0854_0000_routes
#print axioms routed_0854
end FiniteTopology.ExposedUpBeats
