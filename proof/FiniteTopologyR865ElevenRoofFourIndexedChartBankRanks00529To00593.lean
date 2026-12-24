module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00525To00537
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00537To00549
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00549To00561
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00561To00573
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00573To00585
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00585To00597

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00529To00593

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00529To00537

def models : List (Nat × Rows) := [(1971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00529.rows), (1996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00530.rows), (2001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00531.rows), (2006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00532.rows), (2079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00533.rows), (2085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00534.rows), (2105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00535.rows), (2178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00536.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00536.first_cover

end Block00529To00537

namespace Block00537To00545

def models : List (Nat × Rows) := [(2239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00537.rows), (2320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00538.rows), (2417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00539.rows), (3199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00540.rows), (4419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00541.rows), (4429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00542.rows), (4433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00543.rows), (5213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00544.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00544.first_cover

end Block00537To00545

namespace Block00545To00553

def models : List (Nat × Rows) := [(5976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00545.rows), (6034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00546.rows), (6158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00547.rows), (6161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00548.rows), (6187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00549.rows), (6265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00550.rows), (6286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00551.rows), (6307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00552.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00552.first_cover

end Block00545To00553

namespace Block00553To00561

def models : List (Nat × Rows) := [(11750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00553.rows), (11831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00554.rows), (11833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00555.rows), (1735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00556.rows), (1755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00557.rows), (1759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00558.rows), (2771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00559.rows), (2855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00560.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00560.first_cover

end Block00553To00561

namespace Block00561To00569

def models : List (Nat × Rows) := [(2869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00561.rows), (2875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00562.rows), (2933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00563.rows), (3229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00564.rows), (3352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00565.rows), (3363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00566.rows), (3373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00567.rows), (3396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00568.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00568.first_cover

end Block00561To00569

namespace Block00569To00577

def models : List (Nat × Rows) := [(3397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00569.rows), (3414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00570.rows), (3541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00571.rows), (3543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00572.rows), (3560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00573.rows), (3564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00574.rows), (3574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00575.rows), (3686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00576.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00576.first_cover

end Block00569To00577

namespace Block00577To00585

def models : List (Nat × Rows) := [(3705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00577.rows), (3709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00578.rows), (3721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00579.rows), (3802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00580.rows), (3808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00581.rows), (3831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00582.rows), (3895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00583.rows), (3904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00584.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00584.first_cover

end Block00577To00585

namespace Block00585To00593

def models : List (Nat × Rows) := [(3949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00585.rows), (3981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00586.rows), (4042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00587.rows), (4070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00588.rows), (4175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00589.rows), (4181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00590.rows), (4245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00591.rows), (4279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00592.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00592.first_cover

end Block00585To00593


def models : List (Nat × Rows) := (((Block00529To00537.models ++ Block00537To00545.models) ++ (Block00545To00553.models ++ Block00553To00561.models)) ++ ((Block00561To00569.models ++ Block00569To00577.models) ++ (Block00577To00585.models ++ Block00585To00593.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00529To00537.indexed_dispositions Block00537To00545.indexed_dispositions) (DispositionBank.append Block00545To00553.indexed_dispositions Block00553To00561.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00561To00569.indexed_dispositions Block00569To00577.indexed_dispositions) (DispositionBank.append Block00577To00585.indexed_dispositions Block00585To00593.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00529To00593
