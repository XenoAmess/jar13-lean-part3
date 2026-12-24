module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01741To01753
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01753To01765
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01765To01777
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01777To01789
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01789To01801
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01801To01809

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01745To01809

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01745To01753

def models : List (Nat × Rows) := [(9646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01745.rows), (9673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01746.rows), (9700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01747.rows), (9702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01748.rows), (9786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01749.rows), (9792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01750.rows), (9817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01751.rows), (9887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01752.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01752.first_cover

end Block01745To01753

namespace Block01753To01761

def models : List (Nat × Rows) := [(9891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01753.rows), (9906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01754.rows), (9908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01755.rows), (9936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01756.rows), (9937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01757.rows), (10010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01758.rows), (10655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01759.rows), (10657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01760.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01760.first_cover

end Block01753To01761

namespace Block01761To01769

def models : List (Nat × Rows) := [(10659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01761.rows), (10723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01762.rows), (10729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01763.rows), (10796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01764.rows), (10820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01765.rows), (10833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01766.rows), (10835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01767.rows), (10841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01768.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01768.first_cover

end Block01761To01769

namespace Block01769To01777

def models : List (Nat × Rows) := [(10853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01769.rows), (10930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01770.rows), (10932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01771.rows), (10933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01772.rows), (10938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01773.rows), (10939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01774.rows), (10940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01775.rows), (10947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01776.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01776.first_cover

end Block01769To01777

namespace Block01777To01785

def models : List (Nat × Rows) := [(10949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01777.rows), (10980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01778.rows), (10984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01779.rows), (10988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01780.rows), (10990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01781.rows), (10991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01782.rows), (10996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01783.rows), (10997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01784.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01784.first_cover

end Block01777To01785

namespace Block01785To01793

def models : List (Nat × Rows) := [(11030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01785.rows), (11032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01786.rows), (11036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01787.rows), (11040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01788.rows), (11058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01789.rows), (11121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01790.rows), (11127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01791.rows), (11221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01792.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01792.first_cover

end Block01785To01793

namespace Block01793To01801

def models : List (Nat × Rows) := [(11230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01793.rows), (11300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01794.rows), (11373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01795.rows), (11595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01796.rows), (11884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01797.rows), (11886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01798.rows), (11928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01799.rows), (11957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01800.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01800.first_cover

end Block01793To01801

namespace Block01801To01809

def models : List (Nat × Rows) := [(11967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01801.rows), (11975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01802.rows), (11982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01803.rows), (12041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01804.rows), (12143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01805.rows), (12174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01806.rows), (12188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01807.rows), (12220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01808.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01808.first_cover

end Block01801To01809


def models : List (Nat × Rows) := (((Block01745To01753.models ++ Block01753To01761.models) ++ (Block01761To01769.models ++ Block01769To01777.models)) ++ ((Block01777To01785.models ++ Block01785To01793.models) ++ (Block01793To01801.models ++ Block01801To01809.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01745To01753.indexed_dispositions Block01753To01761.indexed_dispositions) (DispositionBank.append Block01761To01769.indexed_dispositions Block01769To01777.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01777To01785.indexed_dispositions Block01785To01793.indexed_dispositions) (DispositionBank.append Block01793To01801.indexed_dispositions Block01801To01809.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01745To01809
