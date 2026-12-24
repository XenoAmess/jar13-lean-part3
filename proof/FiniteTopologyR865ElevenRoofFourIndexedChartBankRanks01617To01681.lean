module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01609To01621
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01621To01633
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01633To01645
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01645To01657
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01657To01669
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01669To01681

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01617To01681

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01617To01625

def models : List (Nat × Rows) := [(1304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01617.rows), (1305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01618.rows), (1329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01619.rows), (1334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01620.rows), (1371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01621.rows), (1420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01622.rows), (1440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01623.rows), (1477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01624.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01624.first_cover

end Block01617To01625

namespace Block01625To01633

def models : List (Nat × Rows) := [(1484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01625.rows), (1538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01626.rows), (1539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01627.rows), (1581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01628.rows), (1604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01629.rows), (1650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01630.rows), (1659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01631.rows), (2581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01632.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01632.first_cover

end Block01625To01633

namespace Block01633To01641

def models : List (Nat × Rows) := [(2588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01633.rows), (2593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01634.rows), (2604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01635.rows), (2636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01636.rows), (2659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01637.rows), (2675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01638.rows), (2677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01639.rows), (2679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01640.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01640.first_cover

end Block01633To01641

namespace Block01641To01649

def models : List (Nat × Rows) := [(2692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01641.rows), (2694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01642.rows), (2696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01643.rows), (2697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01644.rows), (2700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01645.rows), (2720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01646.rows), (2723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01647.rows), (2726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01648.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01648.first_cover

end Block01641To01649

namespace Block01649To01657

def models : List (Nat × Rows) := [(2789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01649.rows), (2816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01650.rows), (2891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01651.rows), (3080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01652.rows), (3140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01653.rows), (3281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01654.rows), (3290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01655.rows), (3295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01656.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01656.first_cover

end Block01649To01657

namespace Block01657To01665

def models : List (Nat × Rows) := [(3297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01657.rows), (3433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01658.rows), (3437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01659.rows), (3633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01660.rows), (3649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01661.rows), (3867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01662.rows), (3870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01663.rows), (3877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01664.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01664.first_cover

end Block01657To01665

namespace Block01665To01673

def models : List (Nat × Rows) := [(3878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01665.rows), (4622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01666.rows), (4624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01667.rows), (4634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01668.rows), (4645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01669.rows), (4646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01670.rows), (4715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01671.rows), (4845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01672.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01672.first_cover

end Block01665To01673

namespace Block01673To01681

def models : List (Nat × Rows) := [(5705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01673.rows), (6079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01674.rows), (6106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01675.rows), (6428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01676.rows), (6442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01677.rows), (6445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01678.rows), (6513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01679.rows), (6548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01680.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01680.first_cover

end Block01673To01681


def models : List (Nat × Rows) := (((Block01617To01625.models ++ Block01625To01633.models) ++ (Block01633To01641.models ++ Block01641To01649.models)) ++ ((Block01649To01657.models ++ Block01657To01665.models) ++ (Block01665To01673.models ++ Block01673To01681.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01617To01625.indexed_dispositions Block01625To01633.indexed_dispositions) (DispositionBank.append Block01633To01641.indexed_dispositions Block01641To01649.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01649To01657.indexed_dispositions Block01657To01665.indexed_dispositions) (DispositionBank.append Block01665To01673.indexed_dispositions Block01673To01681.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01617To01681
