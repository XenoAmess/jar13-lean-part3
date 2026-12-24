module

public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversPilot
public import FiniteTopologyR865ElevenRoofFourBase0115FirstCovers
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedPilotAndSparseCovers

open Topology
universe u

set_option maxRecDepth 16000

def pilotModels : List (Nat × Rows) := [(1241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart0.rows), (16606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart1.rows)]

theorem pilotBank : DispositionBank.{u} pilotModels := by
  intro index row listed
  simp only [pilotModels, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with first | second
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart0.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj second
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart1.first_cover

def sparseModels : List (Nat × Rows) := FullProjectedBase.Base0115.links.map
  (fun entry => (entry.1, entry.2.model))

theorem sparseBank : DispositionBank.{u} sparseModels := by
  intro index row listed
  exact .firstCover (FullProjectedBase.Base0115.indexed_first_covers listed)

def models : List (Nat × Rows) := pilotModels ++ sparseModels

theorem complete_pilot_and_sparse_bank : DispositionBank.{u} models :=
  DispositionBank.append pilotBank sparseBank

theorem count : models.length = 12 := rfl

#print axioms complete_pilot_and_sparse_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedPilotAndSparseCovers
