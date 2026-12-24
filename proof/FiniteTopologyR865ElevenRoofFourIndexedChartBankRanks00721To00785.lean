module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00717To00729
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00729To00741
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00741To00753
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00753To00765
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00765To00777
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00777To00785

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00721To00785

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00721To00729

def models : List (Nat × Rows) := [(11768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00721.rows), (11795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00722.rows), (11800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00723.rows), (11817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00724.rows), (11839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00725.rows), (11901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00726.rows), (11930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00727.rows), (12099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00728.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00728.first_cover

end Block00721To00729

namespace Block00729To00737

def models : List (Nat × Rows) := [(12141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00729.rows), (12194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00730.rows), (12224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00731.rows), (12225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00732.rows), (12283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00733.rows), (12324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00734.rows), (12329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00735.rows), (17816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00736.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00736.first_cover

end Block00729To00737

namespace Block00737To00745

def models : List (Nat × Rows) := [(17826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00737.rows), (17877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00738.rows), (2773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00739.rows), (2830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00740.rows), (2884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00741.rows), (2897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00742.rows), (3222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00743.rows), (3231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00744.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00744.first_cover

end Block00737To00745

namespace Block00745To00753

def models : List (Nat × Rows) := [(3359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00745.rows), (3738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00746.rows), (3819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00747.rows), (3834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00748.rows), (3956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00749.rows), (3999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00750.rows), (4310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00751.rows), (4506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00752.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00752.first_cover

end Block00745To00753

namespace Block00753To00761

def models : List (Nat × Rows) := [(4690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00753.rows), (4795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00754.rows), (4874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00755.rows), (4900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00756.rows), (4963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00757.rows), (4987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00758.rows), (5083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00759.rows), (5174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00760.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00760.first_cover

end Block00753To00761

namespace Block00761To00769

def models : List (Nat × Rows) := [(5204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00761.rows), (5226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00762.rows), (5303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00763.rows), (5380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00764.rows), (6197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00765.rows), (6305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00766.rows), (6481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00767.rows), (6518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00768.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00768.first_cover

end Block00761To00769

namespace Block00769To00777

def models : List (Nat × Rows) := [(6580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00769.rows), (6656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00770.rows), (6685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00771.rows), (11519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00772.rows), (11601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00773.rows), (11741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00774.rows), (11810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00775.rows), (11830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00776.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00776.first_cover

end Block00769To00777

namespace Block00777To00785

def models : List (Nat × Rows) := [(17854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00777.rows), (17864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00778.rows), (3206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00779.rows), (1728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00780.rows), (1730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00781.rows), (1733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00782.rows), (1734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00783.rows), (1737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00784.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00784.first_cover

end Block00777To00785


def models : List (Nat × Rows) := (((Block00721To00729.models ++ Block00729To00737.models) ++ (Block00737To00745.models ++ Block00745To00753.models)) ++ ((Block00753To00761.models ++ Block00761To00769.models) ++ (Block00769To00777.models ++ Block00777To00785.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00721To00729.indexed_dispositions Block00729To00737.indexed_dispositions) (DispositionBank.append Block00737To00745.indexed_dispositions Block00745To00753.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00753To00761.indexed_dispositions Block00761To00769.indexed_dispositions) (DispositionBank.append Block00769To00777.indexed_dispositions Block00777To00785.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00721To00785
