module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01809To01821
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01821To01833
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01833To01845
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01845To01857
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01857To01869
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01869To01881

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01809To01873

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01809To01817

def models : List (Nat × Rows) := [(12249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01809.rows), (12261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01810.rows), (12348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01811.rows), (12354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01812.rows), (12367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01813.rows), (12665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01814.rows), (12722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01815.rows), (12723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01816.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01816.first_cover

end Block01809To01817

namespace Block01817To01825

def models : List (Nat × Rows) := [(12741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01817.rows), (12742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01818.rows), (12743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01819.rows), (12751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01820.rows), (12765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01821.rows), (12800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01822.rows), (12802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01823.rows), (12804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01824.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01824.first_cover

end Block01817To01825

namespace Block01825To01833

def models : List (Nat × Rows) := [(12806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01825.rows), (12830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01826.rows), (12831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01827.rows), (12836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01828.rows), (12837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01829.rows), (12858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01830.rows), (12868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01831.rows), (12881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01832.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01832.first_cover

end Block01825To01833

namespace Block01833To01841

def models : List (Nat × Rows) := [(12887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01833.rows), (12888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01834.rows), (12889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01835.rows), (12913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01836.rows), (12916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01837.rows), (12917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01838.rows), (12919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01839.rows), (12920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01840.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01840.first_cover

end Block01833To01841

namespace Block01841To01849

def models : List (Nat × Rows) := [(12922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01841.rows), (12960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01842.rows), (13003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01843.rows), (13004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01844.rows), (13167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01845.rows), (13205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01846.rows), (13212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01847.rows), (13264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01848.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01848.first_cover

end Block01841To01849

namespace Block01849To01857

def models : List (Nat × Rows) := [(13323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01849.rows), (13326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01850.rows), (13595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01851.rows), (13648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01852.rows), (13651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01853.rows), (13759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01854.rows), (13765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01855.rows), (13795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01856.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01856.first_cover

end Block01849To01857

namespace Block01857To01865

def models : List (Nat × Rows) := [(13876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01857.rows), (13887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01858.rows), (13888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01859.rows), (13889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01860.rows), (13891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01861.rows), (13924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01862.rows), (14030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01863.rows), (14044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01864.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01864.first_cover

end Block01857To01865

namespace Block01865To01873

def models : List (Nat × Rows) := [(14123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01865.rows), (14674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01866.rows), (14889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01867.rows), (17236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01868.rows), (17237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01869.rows), (17265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01870.rows), (17433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01871.rows), (17437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01872.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01872.first_cover

end Block01865To01873


def models : List (Nat × Rows) := (((Block01809To01817.models ++ Block01817To01825.models) ++ (Block01825To01833.models ++ Block01833To01841.models)) ++ ((Block01841To01849.models ++ Block01849To01857.models) ++ (Block01857To01865.models ++ Block01865To01873.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01809To01817.indexed_dispositions Block01817To01825.indexed_dispositions) (DispositionBank.append Block01825To01833.indexed_dispositions Block01833To01841.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01841To01849.indexed_dispositions Block01849To01857.indexed_dispositions) (DispositionBank.append Block01857To01865.indexed_dispositions Block01865To01873.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01809To01873
