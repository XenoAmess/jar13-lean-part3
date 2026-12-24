module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00209To00221
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00221To00233
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00233To00245
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00245To00257
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00257To00269
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00269To00273

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00209To00273

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00209To00217

def models : List (Nat × Rows) := [(2294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00209.rows), (2312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00210.rows), (2347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00211.rows), (2349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00212.rows), (2389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00213.rows), (2404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00214.rows), (2405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00215.rows), (2431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00216.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00216.first_cover

end Block00209To00217

namespace Block00217To00225

def models : List (Nat × Rows) := [(2442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00217.rows), (2459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00218.rows), (5376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00219.rows), (5812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00220.rows), (81, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00221.rows), (85, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00222.rows), (129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00223.rows), (439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00224.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00224.first_cover

end Block00217To00225

namespace Block00225To00233

def models : List (Nat × Rows) := [(499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00225.rows), (745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00226.rows), (773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00227.rows), (787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00228.rows), (795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00229.rows), (842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00230.rows), (934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00231.rows), (1008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00232.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00232.first_cover

end Block00225To00233

namespace Block00233To00241

def models : List (Nat × Rows) := [(1662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00233.rows), (1683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00234.rows), (1871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00235.rows), (1900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00236.rows), (1990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00237.rows), (1993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00238.rows), (2008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00239.rows), (2018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00240.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00240.first_cover

end Block00233To00241

namespace Block00241To00249

def models : List (Nat × Rows) := [(2020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00241.rows), (2039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00242.rows), (2055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00243.rows), (2068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00244.rows), (2081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00245.rows), (2156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00246.rows), (2174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00247.rows), (2216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00248.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00248.first_cover

end Block00241To00249

namespace Block00249To00257

def models : List (Nat × Rows) := [(2218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00249.rows), (2263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00250.rows), (5273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00251.rows), (12, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00252.rows), (15, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00253.rows), (19, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00254.rows), (20, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00255.rows), (24, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00256.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00256.first_cover

end Block00249To00257

namespace Block00257To00265

def models : List (Nat × Rows) := [(26, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00257.rows), (31, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00258.rows), (34, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00259.rows), (77, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00260.rows), (84, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00261.rows), (206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00262.rows), (213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00263.rows), (215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00264.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00264.first_cover

end Block00257To00265

namespace Block00265To00273

def models : List (Nat × Rows) := [(387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00265.rows), (1877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00266.rows), (1878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00267.rows), (1907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00268.rows), (1909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00269.rows), (1912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00270.rows), (1922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00271.rows), (1923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00272.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00272.first_cover

end Block00265To00273


def models : List (Nat × Rows) := (((Block00209To00217.models ++ Block00217To00225.models) ++ (Block00225To00233.models ++ Block00233To00241.models)) ++ ((Block00241To00249.models ++ Block00249To00257.models) ++ (Block00257To00265.models ++ Block00265To00273.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00209To00217.indexed_dispositions Block00217To00225.indexed_dispositions) (DispositionBank.append Block00225To00233.indexed_dispositions Block00233To00241.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00241To00249.indexed_dispositions Block00249To00257.indexed_dispositions) (DispositionBank.append Block00257To00265.indexed_dispositions Block00265To00273.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00209To00273
