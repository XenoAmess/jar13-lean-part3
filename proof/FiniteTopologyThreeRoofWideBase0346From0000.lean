module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10344To10356
public import FiniteTopologyThreeMaskBase0346

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0346_0000 : List Rows := [[1856, 2016, 2032, 2032, 1920, 1728, 1536, 1536, 0, 0, 0]]

theorem wide_0346_0000_routes : ∀ r ∈ wide_0346_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0346_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10349.first_cover)

theorem routed_0346 : Slice [64, 224, 240, 240, 128, 192, 0, 0] Routed.{u} :=
  slice_of_list Base0346.checked (ok := Routed.{u}) wide_0346_0000_routes

#print axioms wide_0346_0000_routes
#print axioms routed_0346
end FiniteTopology.ExposedUpBeats
