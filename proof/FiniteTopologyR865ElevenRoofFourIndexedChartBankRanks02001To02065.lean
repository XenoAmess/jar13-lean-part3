module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02001To02013
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02013To02025
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02025To02037
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02037To02049
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02049To02061
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02061To02073

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02001To02065

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block02001To02009

def models : List (Nat × Rows) := [(6920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02001.rows), (6921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02002.rows), (6939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02003.rows), (6945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02004.rows), (6985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02005.rows), (7016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02006.rows), (7027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02007.rows), (7078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02008.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02008.first_cover

end Block02001To02009

namespace Block02009To02017

def models : List (Nat × Rows) := [(7147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02009.rows), (7155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02010.rows), (7162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02011.rows), (7163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02012.rows), (7164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02013.rows), (7181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02014.rows), (7184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02015.rows), (7196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02016.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02016.first_cover

end Block02009To02017

namespace Block02017To02025

def models : List (Nat × Rows) := [(7202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02017.rows), (7203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02018.rows), (7218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02019.rows), (7225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02020.rows), (7226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02021.rows), (7297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02022.rows), (7305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02023.rows), (7312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02024.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02024.first_cover

end Block02017To02025

namespace Block02025To02033

def models : List (Nat × Rows) := [(7350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02025.rows), (7351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02026.rows), (7362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02027.rows), (7440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02028.rows), (7447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02029.rows), (7572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02030.rows), (7574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02031.rows), (7601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02032.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02032.first_cover

end Block02025To02033

namespace Block02033To02041

def models : List (Nat × Rows) := [(7616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02033.rows), (7626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02034.rows), (7639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02035.rows), (7757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02036.rows), (7778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02037.rows), (7796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02038.rows), (7914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02039.rows), (8305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02040.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02040.first_cover

end Block02033To02041

namespace Block02041To02049

def models : List (Nat × Rows) := [(8366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02041.rows), (8369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02042.rows), (8429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02043.rows), (8430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02044.rows), (8459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02045.rows), (8461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02046.rows), (8464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02047.rows), (8480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02048.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02048.first_cover

end Block02041To02049

namespace Block02049To02057

def models : List (Nat × Rows) := [(8489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02049.rows), (8496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02050.rows), (8543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02051.rows), (8552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02052.rows), (8554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02053.rows), (8563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02054.rows), (8566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02055.rows), (8575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02056.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02056.first_cover

end Block02049To02057

namespace Block02057To02065

def models : List (Nat × Rows) := [(8616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02057.rows), (8626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02058.rows), (8628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02059.rows), (8630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02060.rows), (8635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02061.rows), (8639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02062.rows), (8642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02063.rows), (8644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02064.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02064.first_cover

end Block02057To02065


def models : List (Nat × Rows) := (((Block02001To02009.models ++ Block02009To02017.models) ++ (Block02017To02025.models ++ Block02025To02033.models)) ++ ((Block02033To02041.models ++ Block02041To02049.models) ++ (Block02049To02057.models ++ Block02057To02065.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block02001To02009.indexed_dispositions Block02009To02017.indexed_dispositions) (DispositionBank.append Block02017To02025.indexed_dispositions Block02025To02033.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block02033To02041.indexed_dispositions Block02041To02049.indexed_dispositions) (DispositionBank.append Block02049To02057.indexed_dispositions Block02057To02065.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02001To02065
