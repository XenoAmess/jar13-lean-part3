module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00465To00477
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00477To00489
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00489To00501
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00501To00513
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00513To00525
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00525To00537

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00465To00529

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00465To00473

def models : List (Nat × Rows) := [(5368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00465.rows), (5405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00466.rows), (5421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00467.rows), (5437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00468.rows), (5441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00469.rows), (5507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00470.rows), (5508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00471.rows), (5524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00472.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00472.first_cover

end Block00465To00473

namespace Block00473To00481

def models : List (Nat × Rows) := [(5600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00473.rows), (5779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00474.rows), (5783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00475.rows), (5904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00476.rows), (5909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00477.rows), (6152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00478.rows), (6173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00479.rows), (6184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00480.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00480.first_cover

end Block00473To00481

namespace Block00481To00489

def models : List (Nat × Rows) := [(6200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00481.rows), (6201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00482.rows), (6203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00483.rows), (6207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00484.rows), (6260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00485.rows), (7085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00486.rows), (7359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00487.rows), (11505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00488.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00488.first_cover

end Block00481To00489

namespace Block00489To00497

def models : List (Nat × Rows) := [(11506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00489.rows), (11513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00490.rows), (11515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00491.rows), (11516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00492.rows), (11518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00493.rows), (11521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00494.rows), (11571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00495.rows), (11573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00496.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00496.first_cover

end Block00489To00497

namespace Block00497To00505

def models : List (Nat × Rows) := [(11584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00497.rows), (11608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00498.rows), (11609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00499.rows), (11610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00500.rows), (11611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00501.rows), (11619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00502.rows), (11638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00503.rows), (11640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00504.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00504.first_cover

end Block00497To00505

namespace Block00505To00513

def models : List (Nat × Rows) := [(11644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00505.rows), (11650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00506.rows), (11653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00507.rows), (11657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00508.rows), (11663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00509.rows), (11683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00510.rows), (11684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00511.rows), (11685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00512.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00512.first_cover

end Block00505To00513

namespace Block00513To00521

def models : List (Nat × Rows) := [(11689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00513.rows), (11690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00514.rows), (11719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00515.rows), (11725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00516.rows), (11744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00517.rows), (11773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00518.rows), (11774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00519.rows), (11799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00520.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00520.first_cover

end Block00513To00521

namespace Block00521To00529

def models : List (Nat × Rows) := [(11815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00521.rows), (11821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00522.rows), (78, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00523.rows), (208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00524.rows), (212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00525.rows), (368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00526.rows), (482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00527.rows), (1962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00528.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00528.first_cover

end Block00521To00529


def models : List (Nat × Rows) := (((Block00465To00473.models ++ Block00473To00481.models) ++ (Block00481To00489.models ++ Block00489To00497.models)) ++ ((Block00497To00505.models ++ Block00505To00513.models) ++ (Block00513To00521.models ++ Block00521To00529.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00465To00473.indexed_dispositions Block00473To00481.indexed_dispositions) (DispositionBank.append Block00481To00489.indexed_dispositions Block00489To00497.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00497To00505.indexed_dispositions Block00505To00513.indexed_dispositions) (DispositionBank.append Block00513To00521.indexed_dispositions Block00521To00529.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00465To00529
