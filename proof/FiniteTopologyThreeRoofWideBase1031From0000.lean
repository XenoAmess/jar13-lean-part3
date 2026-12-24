module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt05005To05017
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt05089To05101
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10848To10860
public import FiniteTopologyThreeMaskBase1031

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_1031_0000 : List Rows := [[2040, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [2040, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [2040, 2040, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0], [2040, 2040, 2040, 1920, 1984, 1984, 1792, 1536, 0, 0, 0]]

theorem wide_1031_0000_routes : ∀ r ∈ wide_1031_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_1031_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[2040, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 1792, 1792, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05011.first_cover)
  · exact routed_checked (link := ⟨[2040, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0], [1952, 2040, 2040, 1984, 2016, 1792, 1792, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 5, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05011.first_cover)
  · exact routed_checked (link := ⟨[2040, 2040, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0], [2016, 2040, 2040, 1984, 2016, 1792, 1792, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05091.first_cover)
  · exact routed_checked (link := ⟨[2040, 2040, 2040, 1920, 1984, 1984, 1792, 1536, 0, 0, 0], [2032, 2040, 2040, 2016, 1984, 1792, 1792, 1792, 0, 0, 0], true, [8, 9, 10, 7, 6, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10848.first_cover)

theorem routed_1031 : Slice [248, 248, 248, 128, 192, 192, 0, 0] Routed.{u} :=
  slice_of_list Base1031.checked (ok := Routed.{u}) wide_1031_0000_routes

#print axioms wide_1031_0000_routes
#print axioms routed_1031
end FiniteTopology.ExposedUpBeats
