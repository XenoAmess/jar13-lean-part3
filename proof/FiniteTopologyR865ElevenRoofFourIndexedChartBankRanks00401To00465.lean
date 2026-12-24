module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00393To00405
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00405To00417
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00417To00429
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00429To00441
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00441To00453
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00453To00465

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00401To00465

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00401To00409

def models : List (Nat × Rows) := [(2318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00401.rows), (2462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00402.rows), (3030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00403.rows), (3155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00404.rows), (3162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00405.rows), (3175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00406.rows), (3184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00407.rows), (3327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00408.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00408.first_cover

end Block00401To00409

namespace Block00409To00417

def models : List (Nat × Rows) := [(3512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00409.rows), (3707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00410.rows), (3708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00411.rows), (3712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00412.rows), (3752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00413.rows), (3907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00414.rows), (4079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00415.rows), (4178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00416.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00416.first_cover

end Block00409To00417

namespace Block00417To00425

def models : List (Nat × Rows) := [(4183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00417.rows), (4244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00418.rows), (4261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00419.rows), (4505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00420.rows), (4689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00421.rows), (4695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00422.rows), (4696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00423.rows), (4747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00424.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00424.first_cover

end Block00417To00425

namespace Block00425To00433

def models : List (Nat × Rows) := [(4748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00425.rows), (4751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00426.rows), (4754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00427.rows), (4755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00428.rows), (4757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00429.rows), (4758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00430.rows), (4759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00431.rows), (4788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00432.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00432.first_cover

end Block00425To00433

namespace Block00433To00441

def models : List (Nat × Rows) := [(4875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00433.rows), (4881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00434.rows), (4882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00435.rows), (4887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00436.rows), (4888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00437.rows), (4892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00438.rows), (4894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00439.rows), (4896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00440.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00440.first_cover

end Block00433To00441

namespace Block00441To00449

def models : List (Nat × Rows) := [(4901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00441.rows), (4908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00442.rows), (4909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00443.rows), (4911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00444.rows), (4981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00445.rows), (4982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00446.rows), (4989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00447.rows), (5061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00448.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00448.first_cover

end Block00441To00449

namespace Block00449To00457

def models : List (Nat × Rows) := [(5113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00449.rows), (5130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00450.rows), (5137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00451.rows), (5154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00452.rows), (5155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00453.rows), (5185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00454.rows), (5188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00455.rows), (5198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00456.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00456.first_cover

end Block00449To00457

namespace Block00457To00465

def models : List (Nat × Rows) := [(5240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00457.rows), (5243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00458.rows), (5268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00459.rows), (5280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00460.rows), (5318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00461.rows), (5319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00462.rows), (5337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00463.rows), (5361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00464.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00464.first_cover

end Block00457To00465


def models : List (Nat × Rows) := (((Block00401To00409.models ++ Block00409To00417.models) ++ (Block00417To00425.models ++ Block00425To00433.models)) ++ ((Block00433To00441.models ++ Block00441To00449.models) ++ (Block00449To00457.models ++ Block00457To00465.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00401To00409.indexed_dispositions Block00409To00417.indexed_dispositions) (DispositionBank.append Block00417To00425.indexed_dispositions Block00425To00433.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00433To00441.indexed_dispositions Block00441To00449.indexed_dispositions) (DispositionBank.append Block00449To00457.indexed_dispositions Block00457To00465.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00401To00465
