module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10764To10776
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10440To10452
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04681To04693
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10836To10848
public import FiniteTopologyThreeMaskBase0936

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0936_0000 : List Rows := [[2016, 1784, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [2016, 2040, 1784, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [2016, 2040, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [2016, 2040, 2040, 1728, 1984, 1728, 1536, 1536, 0, 0, 0], [2016, 2040, 2040, 1984, 1728, 1728, 1536, 1536, 0, 0, 0], [2016, 2040, 2040, 1984, 1984, 1728, 1536, 1536, 0, 0, 0]]

theorem wide_0936_0000_routes : ∀ r ∈ wide_0936_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0936_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[2016, 1784, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1280, 2040, 2040, 2016, 2016, 1536, 1536, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10772.first_cover)
  · exact routed_checked (link := ⟨[2016, 2040, 1784, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1280, 2040, 2040, 2016, 2016, 1536, 1536, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 2, 1]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10772.first_cover)
  · exact routed_checked (link := ⟨[2016, 2040, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1792, 2040, 2040, 2016, 2016, 1536, 1536, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10451.first_cover)
  · exact routed_checked (link := ⟨[2016, 2040, 2040, 1728, 1984, 1728, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 2016, 2016, 1536, 1792, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 5, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04686.first_cover)
  · exact routed_checked (link := ⟨[2016, 2040, 2040, 1984, 1728, 1728, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 2016, 2016, 1536, 1792, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 4, 5, 3, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04686.first_cover)
  · exact routed_checked (link := ⟨[2016, 2040, 2040, 1984, 1984, 1728, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 2016, 2016, 1792, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 5, 3, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10838.first_cover)

theorem routed_0936 : Slice [224, 248, 248, 192, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0936.checked (ok := Routed.{u}) wide_0936_0000_routes

#print axioms wide_0936_0000_routes
#print axioms routed_0936
end FiniteTopology.ExposedUpBeats
