module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10596To10608
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10632To10644
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10464To10476
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10524To10536
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10068To10080
public import FiniteTopologyThreeMaskBase0773

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0773_0000 : List Rows := [[1728, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0], [1728, 2040, 2040, 1856, 1920, 1984, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1856, 1920, 1984, 1280, 1536, 0, 0, 0], [1984, 2040, 2040, 1856, 1920, 1984, 1536, 1536, 0, 0, 0]]

theorem wide_0773_0000_routes : ∀ r ∈ wide_0773_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0773_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1728, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0], [1632, 2040, 2040, 1952, 1984, 1536, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10606.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10639.first_cover)
  · exact routed_checked (link := ⟨[1984, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0], [1888, 2040, 2040, 1952, 1984, 1536, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10469.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10525.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10078.first_cover)

theorem routed_0773 : Slice [192, 248, 248, 64, 128, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0773.checked (ok := Routed.{u}) wide_0773_0000_routes

#print axioms wide_0773_0000_routes
#print axioms routed_0773
end FiniteTopology.ExposedUpBeats
