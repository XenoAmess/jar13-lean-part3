module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyThreeMaximalRoutedAppend
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09768To09780
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10104To10116
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09480To09492
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09528To09540
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt10068To10080
public import FiniteTopologyThreeMaskBase0189

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

def wide_0189_0000 : List Rows := [[1800, 2032, 2040, 768, 1280, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1280, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1536, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1280, 1792, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1280, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1536, 1920, 1920, 1536, 0, 0, 0], [1800, 2032, 2040, 1536, 1792, 1920, 1920, 1536, 0, 0, 0]]

theorem wide_0189_0000_routes : ∀ r ∈ wide_0189_0000, Routed.{u} r := by
  intro r hm
  simp only [wide_0189_0000, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact routed_original_132 [1800, 2032, 2040, 768, 1280, 1920, 1920, 1536, 0, 0, 0] (by decide +kernel)
  · exact routed_original_132 [1800, 2032, 2040, 1280, 1280, 1920, 1920, 1536, 0, 0, 0] (by decide +kernel)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09770.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10114.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09480.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09536.first_cover)
  · exact routed_self (.firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart10068.first_cover)

theorem routed_0189 : Slice [8, 240, 248, 0, 0, 128, 128, 0] Routed.{u} :=
  slice_of_list Base0189.checked (ok := Routed.{u}) wide_0189_0000_routes

#print axioms wide_0189_0000_routes
#print axioms routed_0189
end FiniteTopology.ExposedUpBeats
