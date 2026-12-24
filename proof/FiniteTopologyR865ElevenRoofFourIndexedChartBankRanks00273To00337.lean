module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00273To00285
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00285To00297
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00297To00309
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00309To00321
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00321To00333
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00333To00345

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00273To00337

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00273To00281

def models : List (Nat × Rows) := [(1949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00273.rows), (1951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00274.rows), (1959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00275.rows), (1974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00276.rows), (1976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00277.rows), (1979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00278.rows), (1981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00279.rows), (1982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00280.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00280.first_cover

end Block00273To00281

namespace Block00281To00289

def models : List (Nat × Rows) := [(1984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00281.rows), (1987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00282.rows), (2014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00283.rows), (2022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00284.rows), (2025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00285.rows), (2038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00286.rows), (2049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00287.rows), (2056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00288.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00288.first_cover

end Block00281To00289

namespace Block00289To00297

def models : List (Nat × Rows) := [(2067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00289.rows), (2080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00290.rows), (2082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00291.rows), (2102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00292.rows), (2127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00293.rows), (2145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00294.rows), (2158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00295.rows), (2162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00296.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00296.first_cover

end Block00289To00297

namespace Block00297To00305

def models : List (Nat × Rows) := [(2164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00297.rows), (2170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00298.rows), (2187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00299.rows), (2189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00300.rows), (2190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00301.rows), (2215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00302.rows), (2220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00303.rows), (2222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00304.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00304.first_cover

end Block00297To00305

namespace Block00305To00313

def models : List (Nat × Rows) := [(2231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00305.rows), (2249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00306.rows), (2266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00307.rows), (2270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00308.rows), (2279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00309.rows), (2292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00310.rows), (2296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00311.rows), (2297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00312.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00312.first_cover

end Block00305To00313

namespace Block00313To00321

def models : List (Nat × Rows) := [(2302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00313.rows), (2304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00314.rows), (2319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00315.rows), (2321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00316.rows), (2382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00317.rows), (2385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00318.rows), (2402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00319.rows), (2406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00320.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00320.first_cover

end Block00313To00321

namespace Block00321To00329

def models : List (Nat × Rows) := [(2415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00321.rows), (2433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00322.rows), (2437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00323.rows), (2438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00324.rows), (2445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00325.rows), (2461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00326.rows), (2929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00327.rows), (3032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00328.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00328.first_cover

end Block00321To00329

namespace Block00329To00337

def models : List (Nat × Rows) := [(3042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00329.rows), (3164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00330.rows), (3178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00331.rows), (3308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00332.rows), (4765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00333.rows), (4768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00334.rows), (4799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00335.rows), (4802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00336.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00336.first_cover

end Block00329To00337


def models : List (Nat × Rows) := (((Block00273To00281.models ++ Block00281To00289.models) ++ (Block00289To00297.models ++ Block00297To00305.models)) ++ ((Block00305To00313.models ++ Block00313To00321.models) ++ (Block00321To00329.models ++ Block00329To00337.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00273To00281.indexed_dispositions Block00281To00289.indexed_dispositions) (DispositionBank.append Block00289To00297.indexed_dispositions Block00297To00305.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00305To00313.indexed_dispositions Block00313To00321.indexed_dispositions) (DispositionBank.append Block00321To00329.indexed_dispositions Block00329To00337.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00273To00337
