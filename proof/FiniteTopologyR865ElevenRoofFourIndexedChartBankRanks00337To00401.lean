module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00333To00345
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00345To00357
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00357To00369
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00369To00381
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00381To00393
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00393To00405

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00337To00401

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00337To00345

def models : List (Nat × Rows) := [(4889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00337.rows), (4895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00338.rows), (4915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00339.rows), (4990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00340.rows), (5020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00341.rows), (5139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00342.rows), (5140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00343.rows), (5241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00344.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00344.first_cover

end Block00337To00345

namespace Block00345To00353

def models : List (Nat × Rows) := [(5282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00345.rows), (5375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00346.rows), (5501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00347.rows), (5510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00348.rows), (5518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00349.rows), (5521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00350.rows), (5608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00351.rows), (5620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00352.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00352.first_cover

end Block00345To00353

namespace Block00353To00361

def models : List (Nat × Rows) := [(5787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00353.rows), (11508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00354.rows), (11615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00355.rows), (11654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00356.rows), (11726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00357.rows), (11745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00358.rows), (120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00359.rows), (251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00360.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00360.first_cover

end Block00353To00361

namespace Block00361To00369

def models : List (Nat × Rows) := [(1964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00361.rows), (1991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00362.rows), (1992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00363.rows), (1994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00364.rows), (1997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00365.rows), (2007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00366.rows), (2904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00367.rows), (4787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00368.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00368.first_cover

end Block00361To00369

namespace Block00369To00377

def models : List (Nat × Rows) := [(5010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00369.rows), (5192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00370.rows), (5196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00371.rows), (5210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00372.rows), (5216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00373.rows), (5228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00374.rows), (5271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00375.rows), (5321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00376.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00376.first_cover

end Block00369To00377

namespace Block00377To00385

def models : List (Nat × Rows) := [(5657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00377.rows), (11766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00378.rows), (11775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00379.rows), (11791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00380.rows), (11811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00381.rows), (11816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00382.rows), (37, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00383.rows), (381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00384.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00384.first_cover

end Block00377To00385

namespace Block00385To00393

def models : List (Nat × Rows) := [(481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00385.rows), (1824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00386.rows), (1848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00387.rows), (1865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00388.rows), (1869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00389.rows), (1873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00390.rows), (1911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00391.rows), (1938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00392.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00392.first_cover

end Block00385To00393

namespace Block00393To00401

def models : List (Nat × Rows) := [(1999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00393.rows), (2010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00394.rows), (2021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00395.rows), (2088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00396.rows), (2171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00397.rows), (2229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00398.rows), (2241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00399.rows), (2281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00400.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00400.first_cover

end Block00393To00401


def models : List (Nat × Rows) := (((Block00337To00345.models ++ Block00345To00353.models) ++ (Block00353To00361.models ++ Block00361To00369.models)) ++ ((Block00369To00377.models ++ Block00377To00385.models) ++ (Block00385To00393.models ++ Block00393To00401.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00337To00345.indexed_dispositions Block00345To00353.indexed_dispositions) (DispositionBank.append Block00353To00361.indexed_dispositions Block00361To00369.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00369To00377.indexed_dispositions Block00377To00385.indexed_dispositions) (DispositionBank.append Block00385To00393.indexed_dispositions Block00393To00401.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00337To00401
