module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00001To00009
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00009To00017

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00001To00017

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00001To00009

def models : List (Nat × Rows) := [(825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00001.rows), (866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00002.rows), (885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00003.rows), (977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00004.rows), (1615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00005.rows), (2299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00006.rows), (317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00007.rows), (326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00008.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00008.first_cover

end Block00001To00009

namespace Block00009To00017

def models : List (Nat × Rows) := [(335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00009.rows), (423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00010.rows), (433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00011.rows), (490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00012.rows), (610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00013.rows), (614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00014.rows), (620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00015.rows), (741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00016.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00016.first_cover

end Block00009To00017


def models : List (Nat × Rows) := (Block00001To00009.models ++ Block00009To00017.models)

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append Block00001To00009.indexed_dispositions Block00009To00017.indexed_dispositions)

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00001To00017
