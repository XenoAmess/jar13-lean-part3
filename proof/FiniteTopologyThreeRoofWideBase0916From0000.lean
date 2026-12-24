module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10392To10404
public import FiniteTopologyThreeMaskBase0916

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0916_0000 : List Rows := [[2016, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0]]

theorem wide_0916_0000_routes : ∀ r ∈ wide_0916_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0916_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact routed_checked (link := ⟨[2016, 2040, 2040, 1856, 1920, 1728, 1536, 1536, 0, 0, 0], [1888, 2040, 2040, 1952, 1984, 1536, 1536, 1792, 0, 0, 0], true, [8, 9, 10, 6, 7, 3, 4, 5, 0, 1, 2]⟩) (by decide +kernel) (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10400.first_cover)

theorem routed_0916 : Slice [224, 248, 248, 64, 128, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0916.checked (ok := Routed.{u}) wide_0916_0000_routes

#print axioms wide_0916_0000_routes
#print axioms routed_0916
end FiniteTopology.ExposedUpBeats
