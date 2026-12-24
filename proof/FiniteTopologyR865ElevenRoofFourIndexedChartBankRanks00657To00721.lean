module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00657To00669
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00669To00681
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00681To00693
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00693To00705
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00705To00717
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00717To00729

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00657To00721

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00657To00665

def models : List (Nat × Rows) := [(5403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00657.rows), (5408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00658.rows), (5413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00659.rows), (5419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00660.rows), (5593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00661.rows), (5663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00662.rows), (5714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00663.rows), (5717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00664.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00664.first_cover

end Block00657To00665

namespace Block00665To00673

def models : List (Nat × Rows) := [(5738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00665.rows), (5782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00666.rows), (5800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00667.rows), (5903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00668.rows), (5908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00669.rows), (5913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00670.rows), (5927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00671.rows), (6007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00672.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00672.first_cover

end Block00665To00673

namespace Block00673To00681

def models : List (Nat × Rows) := [(6027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00673.rows), (6150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00674.rows), (6157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00675.rows), (6168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00676.rows), (6169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00677.rows), (6171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00678.rows), (6179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00679.rows), (6180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00680.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00680.first_cover

end Block00673To00681

namespace Block00681To00689

def models : List (Nat × Rows) := [(6183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00681.rows), (6192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00682.rows), (6199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00683.rows), (6202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00684.rows), (6210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00685.rows), (6231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00686.rows), (6234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00687.rows), (6242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00688.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00688.first_cover

end Block00681To00689

namespace Block00689To00697

def models : List (Nat × Rows) := [(6249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00689.rows), (6256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00690.rows), (6282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00691.rows), (6303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00692.rows), (6534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00693.rows), (6644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00694.rows), (6670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00695.rows), (6681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00696.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00696.first_cover

end Block00689To00697

namespace Block00697To00705

def models : List (Nat × Rows) := [(6731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00697.rows), (6740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00698.rows), (6871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00699.rows), (6882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00700.rows), (7089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00701.rows), (7318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00702.rows), (7805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00703.rows), (11470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00704.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00704.first_cover

end Block00697To00705

namespace Block00705To00713

def models : List (Nat × Rows) := [(11488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00705.rows), (11495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00706.rows), (11503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00707.rows), (11510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00708.rows), (11522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00709.rows), (11532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00710.rows), (11558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00711.rows), (11560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00712.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00712.first_cover

end Block00705To00713

namespace Block00713To00721

def models : List (Nat × Rows) := [(11642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00713.rows), (11647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00714.rows), (11648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00715.rows), (11655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00716.rows), (11678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00717.rows), (11712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00718.rows), (11756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00719.rows), (11757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00720.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00720.first_cover

end Block00713To00721


def models : List (Nat × Rows) := (((Block00657To00665.models ++ Block00665To00673.models) ++ (Block00673To00681.models ++ Block00681To00689.models)) ++ ((Block00689To00697.models ++ Block00697To00705.models) ++ (Block00705To00713.models ++ Block00713To00721.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00657To00665.indexed_dispositions Block00665To00673.indexed_dispositions) (DispositionBank.append Block00673To00681.indexed_dispositions Block00681To00689.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00689To00697.indexed_dispositions Block00697To00705.indexed_dispositions) (DispositionBank.append Block00705To00713.indexed_dispositions Block00713To00721.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00657To00721
