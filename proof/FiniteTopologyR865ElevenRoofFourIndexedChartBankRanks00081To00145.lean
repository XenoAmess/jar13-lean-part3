module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00077To00089
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00089To00101
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00101To00113
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00113To00125
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00125To00137
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00137To00149

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00081To00145

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00081To00089

def models : List (Nat × Rows) := [(570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00081.rows), (621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00082.rows), (626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00083.rows), (627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00084.rows), (630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00085.rows), (633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00086.rows), (678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00087.rows), (679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00088.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00088.first_cover

end Block00081To00089

namespace Block00089To00097

def models : List (Nat × Rows) := [(682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00089.rows), (748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00090.rows), (790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00091.rows), (800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00092.rows), (802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00093.rows), (808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00094.rows), (809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00095.rows), (810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00096.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00096.first_cover

end Block00089To00097

namespace Block00097To00105

def models : List (Nat × Rows) := [(811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00097.rows), (815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00098.rows), (826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00099.rows), (847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00100.rows), (877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00101.rows), (896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00102.rows), (944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00103.rows), (953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00104.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00104.first_cover

end Block00097To00105

namespace Block00105To00113

def models : List (Nat × Rows) := [(958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00105.rows), (964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00106.rows), (971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00107.rows), (979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00108.rows), (980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00109.rows), (1040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00110.rows), (1078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00111.rows), (1089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00112.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00112.first_cover

end Block00105To00113

namespace Block00113To00121

def models : List (Nat × Rows) := [(1142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00113.rows), (1168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00114.rows), (1196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00115.rows), (1205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00116.rows), (1245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00117.rows), (1259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00118.rows), (1320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00119.rows), (1355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00120.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00120.first_cover

end Block00113To00121

namespace Block00121To00129

def models : List (Nat × Rows) := [(1358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00121.rows), (1369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00122.rows), (1463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00123.rows), (1466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00124.rows), (1472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00125.rows), (1482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00126.rows), (1498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00127.rows), (1502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00128.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00128.first_cover

end Block00121To00129

namespace Block00129To00137

def models : List (Nat × Rows) := [(1535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00129.rows), (1602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00130.rows), (1617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00131.rows), (1621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00132.rows), (1622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00133.rows), (1663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00134.rows), (1665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00135.rows), (1681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00136.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00136.first_cover

end Block00129To00137

namespace Block00137To00145

def models : List (Nat × Rows) := [(1682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00137.rows), (2062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00138.rows), (2277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00139.rows), (362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00140.rows), (425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00141.rows), (483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00142.rows), (839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00143.rows), (932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00144.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00144.first_cover

end Block00137To00145


def models : List (Nat × Rows) := (((Block00081To00089.models ++ Block00089To00097.models) ++ (Block00097To00105.models ++ Block00105To00113.models)) ++ ((Block00113To00121.models ++ Block00121To00129.models) ++ (Block00129To00137.models ++ Block00137To00145.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00081To00089.indexed_dispositions Block00089To00097.indexed_dispositions) (DispositionBank.append Block00097To00105.indexed_dispositions Block00105To00113.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00113To00121.indexed_dispositions Block00121To00129.indexed_dispositions) (DispositionBank.append Block00129To00137.indexed_dispositions Block00137To00145.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00081To00145
