module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02061To02073
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02073To02085
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02085To02097
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02097To02109
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02109To02121
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02121To02133

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02065To02129

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block02065To02073

def models : List (Nat × Rows) := [(8649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02065.rows), (8676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02066.rows), (8683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02067.rows), (8684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02068.rows), (8702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02069.rows), (8705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02070.rows), (8715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02071.rows), (8776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02072.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02072.first_cover

end Block02065To02073

namespace Block02073To02081

def models : List (Nat × Rows) := [(8779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02073.rows), (8786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02074.rows), (8790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02075.rows), (9156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02076.rows), (9183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02077.rows), (9223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02078.rows), (9285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02079.rows), (9307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02080.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02080.first_cover

end Block02073To02081

namespace Block02081To02089

def models : List (Nat × Rows) := [(9356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02081.rows), (9389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02082.rows), (9408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02083.rows), (9441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02084.rows), (9535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02085.rows), (9546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02086.rows), (9549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02087.rows), (9553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02088.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02088.first_cover

end Block02081To02089

namespace Block02089To02097

def models : List (Nat × Rows) := [(9556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02089.rows), (9557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02090.rows), (9560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02091.rows), (9561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02092.rows), (9566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02093.rows), (9631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02094.rows), (9633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02095.rows), (9635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02096.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02096.first_cover

end Block02089To02097

namespace Block02097To02105

def models : List (Nat × Rows) := [(9642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02097.rows), (9644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02098.rows), (9651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02099.rows), (9652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02100.rows), (9655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02101.rows), (9658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02102.rows), (9661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02103.rows), (9664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02104.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02104.first_cover

end Block02097To02105

namespace Block02105To02113

def models : List (Nat × Rows) := [(9665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02105.rows), (9672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02106.rows), (9704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02107.rows), (9708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02108.rows), (9774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02109.rows), (9780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02110.rows), (9784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02111.rows), (9794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02112.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02112.first_cover

end Block02105To02113

namespace Block02113To02121

def models : List (Nat × Rows) := [(9795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02113.rows), (9802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02114.rows), (9807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02115.rows), (9811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02116.rows), (9812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02117.rows), (9818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02118.rows), (9860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02119.rows), (9897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02120.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02120.first_cover

end Block02113To02121

namespace Block02121To02129

def models : List (Nat × Rows) := [(9981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02121.rows), (9995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02122.rows), (10420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02123.rows), (10425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02124.rows), (10505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02125.rows), (10647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02126.rows), (10658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02127.rows), (10695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02128.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02128.first_cover

end Block02121To02129


def models : List (Nat × Rows) := (((Block02065To02073.models ++ Block02073To02081.models) ++ (Block02081To02089.models ++ Block02089To02097.models)) ++ ((Block02097To02105.models ++ Block02105To02113.models) ++ (Block02113To02121.models ++ Block02121To02129.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block02065To02073.indexed_dispositions Block02073To02081.indexed_dispositions) (DispositionBank.append Block02081To02089.indexed_dispositions Block02089To02097.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block02097To02105.indexed_dispositions Block02105To02113.indexed_dispositions) (DispositionBank.append Block02113To02121.indexed_dispositions Block02121To02129.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02065To02129
