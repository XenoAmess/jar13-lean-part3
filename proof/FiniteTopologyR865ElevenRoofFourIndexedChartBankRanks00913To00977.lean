module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00905To00917
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00917To00929
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00929To00941
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00941To00953
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00953To00965
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00965To00977

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00913To00977

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00913To00921

def models : List (Nat × Rows) := [(5966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00913.rows), (5967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00914.rows), (6010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00915.rows), (6030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00916.rows), (6047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00917.rows), (6067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00918.rows), (6124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00919.rows), (6136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00920.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00920.first_cover

end Block00913To00921

namespace Block00921To00929

def models : List (Nat × Rows) := [(6141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00921.rows), (6143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00922.rows), (6163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00923.rows), (6185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00924.rows), (6188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00925.rows), (6218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00926.rows), (6366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00927.rows), (6367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00928.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00928.first_cover

end Block00921To00929

namespace Block00929To00937

def models : List (Nat × Rows) := [(6418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00929.rows), (6424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00930.rows), (6472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00931.rows), (6643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00932.rows), (6668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00933.rows), (6679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00934.rows), (6730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00935.rows), (6739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00936.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00936.first_cover

end Block00929To00937

namespace Block00937To00945

def models : List (Nat × Rows) := [(6849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00937.rows), (6869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00938.rows), (6880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00939.rows), (6884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00940.rows), (7044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00941.rows), (7048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00942.rows), (7052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00943.rows), (7074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00944.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00944.first_cover

end Block00937To00945

namespace Block00945To00953

def models : List (Nat × Rows) := [(7167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00945.rows), (7171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00946.rows), (7175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00947.rows), (7190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00948.rows), (7192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00949.rows), (7211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00950.rows), (7355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00951.rows), (7371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00952.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00952.first_cover

end Block00945To00953

namespace Block00953To00961

def models : List (Nat × Rows) := [(7508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00953.rows), (7516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00954.rows), (7529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00955.rows), (7609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00956.rows), (7635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00957.rows), (7673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00958.rows), (7803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00959.rows), (7846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00960.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00960.first_cover

end Block00953To00961

namespace Block00961To00969

def models : List (Nat × Rows) := [(7851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00961.rows), (8342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00962.rows), (8532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00963.rows), (10624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00964.rows), (11462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00965.rows), (11501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00966.rows), (11553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00967.rows), (11597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00968.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00968.first_cover

end Block00961To00969

namespace Block00969To00977

def models : List (Nat × Rows) := [(11626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00969.rows), (11645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00970.rows), (11805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00971.rows), (11887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00972.rows), (11900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00973.rows), (11904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00974.rows), (11911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00975.rows), (11921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00976.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00976.first_cover

end Block00969To00977


def models : List (Nat × Rows) := (((Block00913To00921.models ++ Block00921To00929.models) ++ (Block00929To00937.models ++ Block00937To00945.models)) ++ ((Block00945To00953.models ++ Block00953To00961.models) ++ (Block00961To00969.models ++ Block00969To00977.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00913To00921.indexed_dispositions Block00921To00929.indexed_dispositions) (DispositionBank.append Block00929To00937.indexed_dispositions Block00937To00945.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00945To00953.indexed_dispositions Block00953To00961.indexed_dispositions) (DispositionBank.append Block00961To00969.indexed_dispositions Block00969To00977.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00913To00977
