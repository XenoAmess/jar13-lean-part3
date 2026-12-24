module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10188To10200
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04057To04069
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10404To10416
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt03877To03889
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10332To10344
public import FiniteTopologyThreeMaskBase0952

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0952_0000 : List Rows := [[1768, 2032, 2040, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [2024, 2032, 1784, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [2024, 2032, 2040, 1280, 1760, 1536, 1536, 1536, 0, 0, 0], [2024, 2032, 2040, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [2024, 2032, 2040, 1792, 1760, 1536, 1536, 1536, 0, 0, 0]]

theorem wide_0952_0000_routes : ∀ r ∈ wide_0952_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0952_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1768, 2032, 2040, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [1536, 2040, 2040, 1280, 1920, 1920, 1920, 1536, 0, 0, 0], true, [8, 9, 10, 3, 5, 6, 7, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10189.first_cover)
  · exact routed_checked (link := ⟨[2024, 2032, 1784, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [768, 2040, 2040, 1280, 1920, 1920, 1920, 1536, 0, 0, 0], true, [8, 9, 10, 3, 5, 6, 7, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04065.first_cover)
  · exact routed_checked (link := ⟨[2024, 2032, 2040, 1280, 1760, 1536, 1536, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1920, 1920, 1920, 1536, 0, 0, 0], true, [8, 9, 10, 3, 5, 6, 7, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10405.first_cover)
  · exact routed_checked (link := ⟨[2024, 2032, 2040, 1536, 1760, 1536, 1536, 1536, 0, 0, 0], [1792, 2040, 2040, 1280, 1920, 1920, 1920, 1536, 0, 0, 0], true, [8, 9, 10, 3, 5, 6, 7, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart03886.first_cover)
  · exact routed_checked (link := ⟨[2024, 2032, 2040, 1792, 1760, 1536, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1920, 1920, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 5, 6, 7, 3, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10333.first_cover)

theorem routed_0952 : Slice [232, 240, 248, 0, 224, 0, 0, 0] Routed.{u} :=
  slice_of_list Base0952.checked (ok := Routed.{u}) wide_0952_0000_routes

#print axioms wide_0952_0000_routes
#print axioms routed_0952
end FiniteTopology.ExposedUpBeats
