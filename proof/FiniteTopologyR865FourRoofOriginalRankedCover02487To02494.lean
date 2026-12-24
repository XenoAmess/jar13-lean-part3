module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02487To02494

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover02487To02494

namespace Group000

def models : List (Nat × Rows) := [(9274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02487.rows), (9397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02488.rows), (8467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02489.rows), (8469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02490.rows), (9712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02491.rows), (18182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02492.rows), (9714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02493.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02493.first_cover

end Group000

def models : List (Nat × Rows) := Group000.models

theorem complete : DispositionBank.{u} models :=
  Group000.dispositions

theorem count : models.length = 7 := rfl

#print axioms complete
#print axioms count
end RankedCover02487To02494

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
