module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01869To01881
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01881To01893
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01893To01905
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01905To01917
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01917To01929
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01929To01941

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01873To01937

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01873To01881

def models : List (Nat × Rows) := [(17806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01873.rows), (17817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01874.rows), (17830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01875.rows), (17838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01876.rows), (17860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01877.rows), (17915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01878.rows), (17917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01879.rows), (17937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01880.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01880.first_cover

end Block01873To01881

namespace Block01881To01889

def models : List (Nat × Rows) := [(17939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01881.rows), (17945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01882.rows), (17946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01883.rows), (18035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01884.rows), (18036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01885.rows), (18042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01886.rows), (18064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01887.rows), (18085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01888.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01888.first_cover

end Block01881To01889

namespace Block01889To01897

def models : List (Nat × Rows) := [(2541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01889.rows), (4698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01890.rows), (4931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01891.rows), (5884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01892.rows), (6819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01893.rows), (7321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01894.rows), (8306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01895.rows), (8785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01896.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01896.first_cover

end Block01889To01897

namespace Block01897To01905

def models : List (Nat × Rows) := [(9262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01897.rows), (9451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01898.rows), (9919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01899.rows), (10433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01900.rows), (11000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01901.rows), (11007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01902.rows), (11046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01903.rows), (11550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01904.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01904.first_cover

end Block01897To01905

namespace Block01905To01913

def models : List (Nat × Rows) := [(12657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01905.rows), (12770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01906.rows), (12833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01907.rows), (12834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01908.rows), (12891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01909.rows), (12904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01910.rows), (13642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01911.rows), (13687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01912.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01912.first_cover

end Block01905To01913

namespace Block01913To01921

def models : List (Nat × Rows) := [(13900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01913.rows), (13990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01914.rows), (13994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01915.rows), (14003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01916.rows), (17918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01917.rows), (18021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01918.rows), (324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01919.rows), (359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01920.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01920.first_cover

end Block01913To01921

namespace Block01921To01929

def models : List (Nat × Rows) := [(431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01921.rows), (441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01922.rows), (452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01923.rows), (459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01924.rows), (475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01925.rows), (539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01926.rows), (545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01927.rows), (578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01928.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01928.first_cover

end Block01921To01929

namespace Block01929To01937

def models : List (Nat × Rows) := [(592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01929.rows), (645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01930.rows), (674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01931.rows), (676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01932.rows), (734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01933.rows), (744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01934.rows), (779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01935.rows), (783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01936.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01936.first_cover

end Block01929To01937


def models : List (Nat × Rows) := (((Block01873To01881.models ++ Block01881To01889.models) ++ (Block01889To01897.models ++ Block01897To01905.models)) ++ ((Block01905To01913.models ++ Block01913To01921.models) ++ (Block01921To01929.models ++ Block01929To01937.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01873To01881.indexed_dispositions Block01881To01889.indexed_dispositions) (DispositionBank.append Block01889To01897.indexed_dispositions Block01897To01905.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01905To01913.indexed_dispositions Block01913To01921.indexed_dispositions) (DispositionBank.append Block01921To01929.indexed_dispositions Block01929To01937.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01873To01937
