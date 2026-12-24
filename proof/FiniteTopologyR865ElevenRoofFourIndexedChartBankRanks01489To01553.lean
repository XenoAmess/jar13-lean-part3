module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01489To01501
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01501To01513
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01513To01525
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01525To01537
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01537To01549
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01549To01561

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01489To01553

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01489To01497

def models : List (Nat × Rows) := [(12557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01489.rows), (12592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01490.rows), (12658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01491.rows), (12687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01492.rows), (12709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01493.rows), (12720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01494.rows), (12759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01495.rows), (12787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01496.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01496.first_cover

end Block01489To01497

namespace Block01497To01505

def models : List (Nat × Rows) := [(12876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01497.rows), (12924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01498.rows), (12925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01499.rows), (12965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01500.rows), (12975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01501.rows), (12981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01502.rows), (13042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01503.rows), (13049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01504.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01504.first_cover

end Block01497To01505

namespace Block01505To01513

def models : List (Nat × Rows) := [(13242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01505.rows), (13509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01506.rows), (13562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01507.rows), (13619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01508.rows), (13659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01509.rows), (13716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01510.rows), (13742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01511.rows), (13916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01512.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01512.first_cover

end Block01505To01513

namespace Block01513To01521

def models : List (Nat × Rows) := [(13960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01513.rows), (17228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01514.rows), (17231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01515.rows), (17256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01516.rows), (17435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01517.rows), (17813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01518.rows), (17857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01519.rows), (17869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01520.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01520.first_cover

end Block01513To01521

namespace Block01521To01529

def models : List (Nat × Rows) := [(17901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01521.rows), (17905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01522.rows), (17916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01523.rows), (17947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01524.rows), (17961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01525.rows), (17962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01526.rows), (17967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01527.rows), (18032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01528.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01528.first_cover

end Block01521To01529

namespace Block01529To01537

def models : List (Nat × Rows) := [(18066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01529.rows), (18080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01530.rows), (562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01531.rows), (668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01532.rows), (1002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01533.rows), (1160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01534.rows), (1182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01535.rows), (1189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01536.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01536.first_cover

end Block01529To01537

namespace Block01537To01545

def models : List (Nat × Rows) := [(1216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01537.rows), (1234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01538.rows), (1319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01539.rows), (1342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01540.rows), (1437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01541.rows), (1563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01542.rows), (1634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01543.rows), (2972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01544.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01544.first_cover

end Block01537To01545

namespace Block01545To01553

def models : List (Nat × Rows) := [(3642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01545.rows), (4849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01546.rows), (4957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01547.rows), (5038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01548.rows), (5255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01549.rows), (5536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01550.rows), (6554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01551.rows), (6845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01552.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01552.first_cover

end Block01545To01553


def models : List (Nat × Rows) := (((Block01489To01497.models ++ Block01497To01505.models) ++ (Block01505To01513.models ++ Block01513To01521.models)) ++ ((Block01521To01529.models ++ Block01529To01537.models) ++ (Block01537To01545.models ++ Block01545To01553.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01489To01497.indexed_dispositions Block01497To01505.indexed_dispositions) (DispositionBank.append Block01505To01513.indexed_dispositions Block01513To01521.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01521To01529.indexed_dispositions Block01529To01537.indexed_dispositions) (DispositionBank.append Block01537To01545.indexed_dispositions Block01545To01553.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01489To01553
