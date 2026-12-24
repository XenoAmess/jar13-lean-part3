module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10476To10488
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10608To10620
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10740To10752
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10668To10680
public import FiniteTopologyThreeMaskBase0866

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0866_0000 : List Rows := [[2008, 2024, 2032, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1920, 1984, 1984, 1536, 1536, 0, 0, 0], [2008, 2024, 2032, 1920, 1984, 1984, 1792, 1536, 0, 0, 0]]

theorem wide_0866_0000_routes : ∀ r ∈ wide_0866_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0866_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [1824, 2040, 2040, 1984, 2016, 768, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10478.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 768, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10608.first_cover)
  · exact routed_checked (link := ⟨[2008, 2024, 2032, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 768, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 5, 4, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10608.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10740.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10674.first_cover)

theorem routed_0866 : Slice [216, 232, 240, 128, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0866.checked (ok := Routed.{u}) wide_0866_0000_routes

#print axioms wide_0866_0000_routes
#print axioms routed_0866
end FiniteTopology.ExposedUpBeats
