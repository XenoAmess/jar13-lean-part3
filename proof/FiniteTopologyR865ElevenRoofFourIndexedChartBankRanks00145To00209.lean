module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00137To00149
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00149To00161
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00161To00173
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00173To00185
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00185To00197
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00197To00209

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00145To00209

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00145To00153

def models : List (Nat × Rows) := [(991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00145.rows), (1435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00146.rows), (1534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00147.rows), (1589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00148.rows), (1627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00149.rows), (2019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00150.rows), (2230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00151.rows), (2418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00152.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00152.first_cover

end Block00145To00153

namespace Block00153To00161

def models : List (Nat × Rows) := [(6281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00153.rows), (27, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00154.rows), (36, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00155.rows), (91, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00156.rows), (95, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00157.rows), (124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00158.rows), (128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00159.rows), (262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00160.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00160.first_cover

end Block00153To00161

namespace Block00161To00169

def models : List (Nat × Rows) := [(397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00161.rows), (402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00162.rows), (415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00163.rows), (436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00164.rows), (448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00165.rows), (477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00166.rows), (494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00167.rows), (505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00168.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00168.first_cover

end Block00161To00169

namespace Block00169To00177

def models : List (Nat × Rows) := [(801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00169.rows), (883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00170.rows), (887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00171.rows), (895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00172.rows), (905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00173.rows), (914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00174.rows), (922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00175.rows), (962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00176.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00176.first_cover

end Block00169To00177

namespace Block00177To00185

def models : List (Nat × Rows) := [(976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00177.rows), (1006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00178.rows), (1139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00179.rows), (1201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00180.rows), (1551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00181.rows), (1614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00182.rows), (1902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00183.rows), (1905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00184.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00184.first_cover

end Block00177To00185

namespace Block00185To00193

def models : List (Nat × Rows) := [(2015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00185.rows), (2026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00186.rows), (2036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00187.rows), (2040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00188.rows), (2047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00189.rows), (2057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00190.rows), (2061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00191.rows), (2069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00192.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00192.first_cover

end Block00185To00193

namespace Block00193To00201

def models : List (Nat × Rows) := [(2078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00193.rows), (2160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00194.rows), (2172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00195.rows), (2184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00196.rows), (2185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00197.rows), (2186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00198.rows), (2188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00199.rows), (2193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00200.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00200.first_cover

end Block00193To00201

namespace Block00201To00209

def models : List (Nat × Rows) := [(2225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00201.rows), (2228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00202.rows), (2252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00203.rows), (2253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00204.rows), (2258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00205.rows), (2267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00206.rows), (2268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00207.rows), (2276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00208.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00208.first_cover

end Block00201To00209


def models : List (Nat × Rows) := (((Block00145To00153.models ++ Block00153To00161.models) ++ (Block00161To00169.models ++ Block00169To00177.models)) ++ ((Block00177To00185.models ++ Block00185To00193.models) ++ (Block00193To00201.models ++ Block00201To00209.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00145To00153.indexed_dispositions Block00153To00161.indexed_dispositions) (DispositionBank.append Block00161To00169.indexed_dispositions Block00169To00177.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00177To00185.indexed_dispositions Block00185To00193.indexed_dispositions) (DispositionBank.append Block00193To00201.indexed_dispositions Block00201To00209.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00145To00209
