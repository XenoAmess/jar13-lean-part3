module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10488To10500
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10656To10668
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10368To10380
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10584To10596
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10668To10680
public import FiniteTopologyThreeMaskBase0776

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0776_0000 : List Rows := [[1728, 2040, 2040, 1920, 1920, 1728, 1536, 1536, 0, 0, 0], [1728, 2040, 2040, 1920, 1920, 1984, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1920, 1920, 1728, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1920, 1920, 1984, 1536, 1536, 0, 0, 0], [1984, 2040, 2040, 1920, 1920, 1984, 1792, 1536, 0, 0, 0]]

theorem wide_0776_0000_routes : ∀ r ∈ wide_0776_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0776_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact routed_checked (link := ⟨[1728, 2040, 2040, 1920, 1920, 1728, 1536, 1536, 0, 0, 0], [1632, 2040, 2040, 1920, 2016, 1536, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10494.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10665.first_cover)
  · exact routed_checked (link := ⟨[1984, 2040, 2040, 1920, 1920, 1728, 1536, 1536, 0, 0, 0], [1888, 2040, 2040, 1920, 2016, 1536, 1536, 1536, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10375.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10586.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10676.first_cover)

theorem routed_0776 : Slice [192, 248, 248, 128, 128, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0776.checked (ok := Routed.{u}) wide_0776_0000_routes

#print axioms wide_0776_0000_routes
#print axioms routed_0776
end FiniteTopology.ExposedUpBeats
