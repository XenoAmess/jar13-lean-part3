module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10728To10740
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10692To10704
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04357To04369
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04681To04693
public import FiniteTopologyThreeMaskBase0804

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0804_0000 : List Rows := [[1992, 2032, 2040, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1920, 1984, 1984, 1792, 1536, 0, 0, 0]]

theorem wide_0804_0000_routes : ∀ r ∈ wide_0804_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0804_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [1824, 2040, 2040, 1984, 2016, 1280, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10737.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 1280, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10703.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 1280, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 5, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10703.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04365.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04687.first_cover)

theorem routed_0804 : Slice [200, 240, 248, 128, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0804.checked (ok := Routed.{u}) wide_0804_0000_routes

#print axioms wide_0804_0000_routes
#print axioms routed_0804
end FiniteTopology.ExposedUpBeats
