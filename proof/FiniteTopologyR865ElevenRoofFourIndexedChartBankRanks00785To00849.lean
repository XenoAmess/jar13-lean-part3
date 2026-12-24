module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00785To00797
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00797To00809
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00809To00821
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00821To00833
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00833To00845
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00845To00857

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00785To00849

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00785To00793

def models : List (Nat × Rows) := [(1753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00785.rows), (1756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00786.rows), (2808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00787.rows), (2812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00788.rows), (2823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00789.rows), (3163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00790.rows), (3169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00791.rows), (3208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00792.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00792.first_cover

end Block00785To00793

namespace Block00793To00801

def models : List (Nat × Rows) := [(3209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00793.rows), (3228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00794.rows), (3299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00795.rows), (3305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00796.rows), (3309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00797.rows), (3312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00798.rows), (3314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00799.rows), (3319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00800.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00800.first_cover

end Block00793To00801

namespace Block00801To00809

def models : List (Nat × Rows) := [(3328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00801.rows), (3337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00802.rows), (3341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00803.rows), (3342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00804.rows), (3345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00805.rows), (3395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00806.rows), (3399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00807.rows), (3407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00808.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00808.first_cover

end Block00801To00809

namespace Block00809To00817

def models : List (Nat × Rows) := [(3410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00809.rows), (3413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00810.rows), (3415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00811.rows), (3529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00812.rows), (3531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00813.rows), (3532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00814.rows), (3539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00815.rows), (3566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00816.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00816.first_cover

end Block00809To00817

namespace Block00817To00825

def models : List (Nat × Rows) := [(3635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00817.rows), (3647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00818.rows), (3650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00819.rows), (3701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00820.rows), (3734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00821.rows), (3740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00822.rows), (3741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00823.rows), (3743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00824.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00824.first_cover

end Block00817To00825

namespace Block00825To00833

def models : List (Nat × Rows) := [(3744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00825.rows), (3760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00826.rows), (3772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00827.rows), (3779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00828.rows), (3807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00829.rows), (3818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00830.rows), (3833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00831.rows), (3872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00832.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00832.first_cover

end Block00825To00833

namespace Block00833To00841

def models : List (Nat × Rows) := [(3879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00833.rows), (3909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00834.rows), (3916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00835.rows), (3933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00836.rows), (3940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00837.rows), (3943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00838.rows), (3983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00839.rows), (3985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00840.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00840.first_cover

end Block00833To00841

namespace Block00841To00849

def models : List (Nat × Rows) := [(4031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00841.rows), (4051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00842.rows), (4057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00843.rows), (4072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00844.rows), (4073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00845.rows), (4074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00846.rows), (4227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00847.rows), (4247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00848.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00848.first_cover

end Block00841To00849


def models : List (Nat × Rows) := (((Block00785To00793.models ++ Block00793To00801.models) ++ (Block00801To00809.models ++ Block00809To00817.models)) ++ ((Block00817To00825.models ++ Block00825To00833.models) ++ (Block00833To00841.models ++ Block00841To00849.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00785To00793.indexed_dispositions Block00793To00801.indexed_dispositions) (DispositionBank.append Block00801To00809.indexed_dispositions Block00809To00817.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00817To00825.indexed_dispositions Block00825To00833.indexed_dispositions) (DispositionBank.append Block00833To00841.indexed_dispositions Block00841To00849.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00785To00849
