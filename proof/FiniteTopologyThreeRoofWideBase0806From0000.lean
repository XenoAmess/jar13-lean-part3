module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10716To10728
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10656To10668
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt04537To04549
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10680To10692
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10812To10824
public import FiniteTopologyThreeMaskBase0806

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0806_0000 : List Rows := [[1992, 1776, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 1784, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1728, 1728, 1984, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1728, 1984, 1728, 1536, 1536, 0, 0, 0], [1992, 2032, 2040, 1728, 1984, 1984, 1536, 1536, 0, 0, 0]]

theorem wide_0806_0000_routes : ∀ r ∈ wide_0806_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0806_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1992, 1776, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1536, 2040, 2040, 2016, 2016, 1280, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 4, 5, 3, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10721.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 1784, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [768, 2040, 2040, 2016, 2016, 1280, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 4, 5, 3, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10664.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0], [1792, 2040, 2040, 2016, 2016, 1280, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 4, 5, 3, 1, 0, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart04547.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1728, 1728, 1984, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 2016, 2016, 1536, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 4, 3, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10689.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1728, 1984, 1728, 1536, 1536, 0, 0, 0], [1920, 2040, 2040, 2016, 2016, 1536, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 5, 3, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10689.first_cover)
  · exact routed_checked (link := ⟨[1992, 2032, 2040, 1728, 1984, 1984, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 2016, 2016, 1280, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10821.first_cover)

theorem routed_0806 : Slice [200, 240, 248, 192, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0806.checked (ok := Routed.{u}) wide_0806_0000_routes

#print axioms wide_0806_0000_routes
#print axioms routed_0806
end FiniteTopology.ExposedUpBeats
