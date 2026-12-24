module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10476To10488
public import FiniteTopologyThreeMaskBase0968

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0968_0000 : List Rows := [[2024, 2032, 2040, 1920, 1760, 1536, 1536, 1536, 0, 0, 0]]

theorem wide_0968_0000_routes : ∀ r ∈ wide_0968_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0968_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact routed_checked (link := ⟨[2024, 2032, 2040, 1920, 1760, 1536, 1536, 1536, 0, 0, 0], [1856, 2040, 2040, 1920, 1920, 1984, 1280, 1536, 0, 0, 0], true, [8, 9, 10, 5, 6, 7, 3, 4, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10486.first_cover)

theorem routed_0968 : Slice [232, 240, 248, 128, 224, 0, 0, 0] Routed.{u} :=
  slice_of_list Base0968.checked (ok := Routed.{u}) wide_0968_0000_routes

#print axioms wide_0968_0000_routes
#print axioms routed_0968
end FiniteTopology.ExposedUpBeats
