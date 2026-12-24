module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00585To00597
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00597To00609
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00609To00621
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00621To00633
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00633To00645
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00645To00657

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00593To00657

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00593To00601

def models : List (Nat × Rows) := [(4283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00593.rows), (4304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00594.rows), (4408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00595.rows), (4495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00596.rows), (4496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00597.rows), (4503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00598.rows), (4561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00599.rows), (4663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00600.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00600.first_cover

end Block00593To00601

namespace Block00601To00609

def models : List (Nat × Rows) := [(4666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00601.rows), (4697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00602.rows), (4764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00603.rows), (4801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00604.rows), (4804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00605.rows), (4809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00606.rows), (4880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00607.rows), (4891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00608.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00608.first_cover

end Block00601To00609

namespace Block00609To00617

def models : List (Nat × Rows) := [(4898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00609.rows), (4899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00610.rows), (4907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00611.rows), (4920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00612.rows), (4976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00613.rows), (4985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00614.rows), (4995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00615.rows), (5000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00616.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00616.first_cover

end Block00609To00617

namespace Block00617To00625

def models : List (Nat × Rows) := [(5005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00617.rows), (5011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00618.rows), (5023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00619.rows), (5032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00620.rows), (5034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00621.rows), (5053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00622.rows), (5060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00623.rows), (5064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00624.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00624.first_cover

end Block00617To00625

namespace Block00625To00633

def models : List (Nat × Rows) := [(5075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00625.rows), (5077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00626.rows), (5079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00627.rows), (5080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00628.rows), (5108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00629.rows), (5119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00630.rows), (5124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00631.rows), (5141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00632.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00632.first_cover

end Block00625To00633

namespace Block00633To00641

def models : List (Nat × Rows) := [(5152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00633.rows), (5166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00634.rows), (5168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00635.rows), (5189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00636.rows), (5193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00637.rows), (5194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00638.rows), (5199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00639.rows), (5202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00640.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00640.first_cover

end Block00633To00641

namespace Block00641To00649

def models : List (Nat × Rows) := [(5214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00641.rows), (5215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00642.rows), (5238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00643.rows), (5242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00644.rows), (5264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00645.rows), (5316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00646.rows), (5334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00647.rows), (5339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00648.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00648.first_cover

end Block00641To00649

namespace Block00649To00657

def models : List (Nat × Rows) := [(5352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00649.rows), (5353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00650.rows), (5354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00651.rows), (5355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00652.rows), (5371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00653.rows), (5396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00654.rows), (5397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00655.rows), (5402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00656.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00656.first_cover

end Block00649To00657


def models : List (Nat × Rows) := (((Block00593To00601.models ++ Block00601To00609.models) ++ (Block00609To00617.models ++ Block00617To00625.models)) ++ ((Block00625To00633.models ++ Block00633To00641.models) ++ (Block00641To00649.models ++ Block00649To00657.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00593To00601.indexed_dispositions Block00601To00609.indexed_dispositions) (DispositionBank.append Block00609To00617.indexed_dispositions Block00617To00625.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00625To00633.indexed_dispositions Block00633To00641.indexed_dispositions) (DispositionBank.append Block00641To00649.indexed_dispositions Block00649To00657.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00593To00657
