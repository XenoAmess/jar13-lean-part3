module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00845To00857
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00857To00869
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00869To00881
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00881To00893
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00893To00905
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00905To00917

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00849To00913

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00849To00857

def models : List (Nat × Rows) := [(4260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00849.rows), (4280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00850.rows), (4284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00851.rows), (4285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00852.rows), (4309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00853.rows), (4370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00854.rows), (4466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00855.rows), (4478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00856.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00856.first_cover

end Block00849To00857

namespace Block00857To00865

def models : List (Nat × Rows) := [(4499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00857.rows), (4500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00858.rows), (4533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00859.rows), (4537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00860.rows), (4538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00861.rows), (4545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00862.rows), (4581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00863.rows), (4639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00864.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00864.first_cover

end Block00857To00865

namespace Block00865To00873

def models : List (Nat × Rows) := [(4671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00865.rows), (4681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00866.rows), (4749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00867.rows), (4778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00868.rows), (4836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00869.rows), (4837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00870.rows), (4842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00871.rows), (4843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00872.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00872.first_cover

end Block00865To00873

namespace Block00873To00881

def models : List (Nat × Rows) := [(4848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00873.rows), (4853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00874.rows), (4859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00875.rows), (4861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00876.rows), (5002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00877.rows), (5042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00878.rows), (5057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00879.rows), (5203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00880.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00880.first_cover

end Block00873To00881

namespace Block00881To00889

def models : List (Nat × Rows) := [(5206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00881.rows), (5266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00882.rows), (5278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00883.rows), (5285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00884.rows), (5286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00885.rows), (5320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00886.rows), (5346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00887.rows), (5357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00888.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00888.first_cover

end Block00881To00889

namespace Block00889To00897

def models : List (Nat × Rows) := [(5382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00889.rows), (5383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00890.rows), (5415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00891.rows), (5416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00892.rows), (5546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00893.rows), (5555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00894.rows), (5570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00895.rows), (5656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00896.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00896.first_cover

end Block00889To00897

namespace Block00897To00905

def models : List (Nat × Rows) := [(5672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00897.rows), (5681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00898.rows), (5688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00899.rows), (5692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00900.rows), (5739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00901.rows), (5744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00902.rows), (5803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00903.rows), (5836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00904.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00904.first_cover

end Block00897To00905

namespace Block00905To00913

def models : List (Nat × Rows) := [(5844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00905.rows), (5877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00906.rows), (5878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00907.rows), (5905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00908.rows), (5911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00909.rows), (5915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00910.rows), (5919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00911.rows), (5960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00912.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00912.first_cover

end Block00905To00913


def models : List (Nat × Rows) := (((Block00849To00857.models ++ Block00857To00865.models) ++ (Block00865To00873.models ++ Block00873To00881.models)) ++ ((Block00881To00889.models ++ Block00889To00897.models) ++ (Block00897To00905.models ++ Block00905To00913.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00849To00857.indexed_dispositions Block00857To00865.indexed_dispositions) (DispositionBank.append Block00865To00873.indexed_dispositions Block00873To00881.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00881To00889.indexed_dispositions Block00889To00897.indexed_dispositions) (DispositionBank.append Block00897To00905.indexed_dispositions Block00905To00913.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00849To00913
