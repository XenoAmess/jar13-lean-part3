module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01097To01109
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01109To01121
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01121To01133
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01133To01145
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01145To01157
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01157To01169

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01105To01169

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01105To01113

def models : List (Nat × Rows) := [(4346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01105.rows), (4365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01106.rows), (4368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01107.rows), (4650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01108.rows), (4652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01109.rows), (4657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01110.rows), (4662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01111.rows), (4667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01112.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01112.first_cover

end Block01105To01113

namespace Block01113To01121

def models : List (Nat × Rows) := [(4669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01113.rows), (4686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01114.rows), (4717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01115.rows), (4722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01116.rows), (4726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01117.rows), (4732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01118.rows), (4736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01119.rows), (4839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01120.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01120.first_cover

end Block01113To01121

namespace Block01121To01129

def models : List (Nat × Rows) := [(4844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01121.rows), (4846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01122.rows), (4855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01123.rows), (4856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01124.rows), (4926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01125.rows), (4955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01126.rows), (5045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01127.rows), (5047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01128.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01128.first_cover

end Block01121To01129

namespace Block01129To01137

def models : List (Nat × Rows) := [(5169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01129.rows), (5172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01130.rows), (5254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01131.rows), (5310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01132.rows), (5312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01133.rows), (5386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01134.rows), (5561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01135.rows), (5769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01136.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01136.first_cover

end Block01129To01137

namespace Block01137To01145

def models : List (Nat × Rows) := [(6425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01137.rows), (6426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01138.rows), (6446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01139.rows), (6504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01140.rows), (6564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01141.rows), (6567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01142.rows), (6737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01143.rows), (6738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01144.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01144.first_cover

end Block01137To01145

namespace Block01145To01153

def models : List (Nat × Rows) := [(6758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01145.rows), (6769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01146.rows), (6772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01147.rows), (6837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01148.rows), (6844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01149.rows), (6928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01150.rows), (6937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01151.rows), (6980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01152.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01152.first_cover

end Block01145To01153

namespace Block01153To01161

def models : List (Nat × Rows) := [(7110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01153.rows), (7114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01154.rows), (7122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01155.rows), (7123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01156.rows), (7127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01157.rows), (7191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01158.rows), (7316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01159.rows), (7404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01160.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01160.first_cover

end Block01153To01161

namespace Block01161To01169

def models : List (Nat × Rows) := [(7432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01161.rows), (7452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01162.rows), (7469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01163.rows), (7502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01164.rows), (7511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01165.rows), (7518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01166.rows), (7523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01167.rows), (7632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01168.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01168.first_cover

end Block01161To01169


def models : List (Nat × Rows) := (((Block01105To01113.models ++ Block01113To01121.models) ++ (Block01121To01129.models ++ Block01129To01137.models)) ++ ((Block01137To01145.models ++ Block01145To01153.models) ++ (Block01153To01161.models ++ Block01161To01169.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01105To01113.indexed_dispositions Block01113To01121.indexed_dispositions) (DispositionBank.append Block01121To01129.indexed_dispositions Block01129To01137.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01137To01145.indexed_dispositions Block01145To01153.indexed_dispositions) (DispositionBank.append Block01153To01161.indexed_dispositions Block01161To01169.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01105To01169
