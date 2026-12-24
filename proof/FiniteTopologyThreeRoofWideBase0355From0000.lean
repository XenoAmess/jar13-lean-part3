module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10668To10680
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10680To10692
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10452To10464
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10692To10704
public import FiniteTopologyThreeMaskBase0355

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0355_0000 : List Rows := [[1856, 2040, 2040, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1984, 1984, 1280, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0]]

theorem wide_0355_0000_routes : ∀ r ∈ wide_0355_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0355_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1856, 2040, 2040, 1920, 1728, 1728, 1536, 1536, 0, 0, 0], [1824, 2040, 2040, 1984, 1760, 1536, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10675.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10686.first_cover)
  · exact routed_checked (link := ⟨[1856, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10686.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10461.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10696.first_cover)

theorem routed_0355 : Slice [64, 248, 248, 128, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0355.checked (ok := Routed.{u}) wide_0355_0000_routes

#print axioms wide_0355_0000_routes
#print axioms routed_0355
end FiniteTopology.ExposedUpBeats
