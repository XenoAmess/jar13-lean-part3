module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10164To10176
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09204To09216
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08976To08988
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10092To10104
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08724To08736
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10248To10260
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10296To10308
public import FiniteTopologyThreeMaskBase0842

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0842_0000 : List Rows := [[2000, 2024, 2040, 768, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 1280, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 1280, 1856, 1920, 1536, 1536, 0, 0, 0], [2000, 2024, 2040, 1536, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 1536, 1856, 1920, 1536, 1536, 0, 0, 0], [2000, 2024, 2040, 1792, 1856, 1920, 1280, 1536, 0, 0, 0], [2000, 2024, 2040, 1792, 1856, 1920, 1536, 1536, 0, 0, 0]]

theorem wide_0842_0000_routes : ∀ r ∈ wide_0842_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0842_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10174.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09213.first_cover)
  · exact routed_checked (link := ⟨[2000, 2024, 2040, 1280, 1856, 1920, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1280, 1856, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 3, 7, 6, 5, 4, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08984.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10097.first_cover)
  · exact routed_checked (link := ⟨[2000, 2024, 2040, 1536, 1856, 1920, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1280, 1856, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 3, 7, 6, 5, 4, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08728.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10249.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10303.first_cover)

theorem routed_0842 : Slice [208, 232, 248, 0, 64, 128, 0, 0] Routed.{u} :=
  slice_of_list Base0842.checked (ok := Routed.{u}) wide_0842_0000_routes

#print axioms wide_0842_0000_routes
#print axioms routed_0842
end FiniteTopology.ExposedUpBeats
