module

public import FiniteTopologyThreeMaximaSliceOutcome
public import FiniteTopologyR865OriginalElevenThreeRoofRelabelChunk0008At0000To0008
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02305To02317
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08544To08556
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt02149To02161
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07404To07416
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt01609To01621
public import FiniteTopologyR865OriginalElevenThreeRoofRelabelChunk0008At0132To0140
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07644To07656
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt08196To08208
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07812To07824
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt00841To00853
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt05736To05748
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt07908To07920
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09924To09936
public import FiniteTopologyR865ElevenOldRoof3OriginalFirstCoversAt09708To09720

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee R865OriginalElevenRoofFour
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 72000

theorem routed_append {xs ys : List Rows}
    (left : ∀ r ∈ xs, Routed.{u} r) (right : ∀ r ∈ ys, Routed.{u} r) :
    ∀ r ∈ xs ++ ys, Routed.{u} r := by
  intro r h
  rcases List.mem_append.mp h with l | t
  · exact left r l
  · exact right r t

theorem routed_original_000 : ∀ r ∈ R865ElevenThreeRoofOriginalRelabel.Chunk0008At0000To0008.originalRows, Routed.{u} r := by
  have disposition : ∀ m ∈ R865ElevenThreeRoofOriginalRelabel.Chunk0008At0000To0008.originalModelSlice, ModelDisposition.{u} m := by
    intro m hm
    simp only [R865ElevenThreeRoofOriginalRelabel.Chunk0008At0000To0008.originalModelSlice, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02314.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08549.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart02160.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07410.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart01614.first_cover
  intro r listed
  exact routed_old R865ElevenThreeRoofOriginalRelabel.Chunk0008At0000To0008.archivedRoutes_checked disposition listed

theorem routed_original_132 : ∀ r ∈ R865ElevenThreeRoofOriginalRelabel.Chunk0008At0132To0140.originalRows, Routed.{u} r := by
  have disposition : ∀ m ∈ R865ElevenThreeRoofOriginalRelabel.Chunk0008At0132To0140.originalModelSlice, ModelDisposition.{u} m := by
    intro m hm
    simp only [R865ElevenThreeRoofOriginalRelabel.Chunk0008At0132To0140.originalModelSlice, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07647.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart08196.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07822.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart00845.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart05747.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart07913.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09932.first_cover
    · exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof3OldChart09712.first_cover
  intro r listed
  exact routed_old R865ElevenThreeRoofOriginalRelabel.Chunk0008At0132To0140.archivedRoutes_checked disposition listed


#print axioms routed_append
#print axioms routed_original_000
#print axioms routed_original_132
end FiniteTopology.ExposedUpBeats
