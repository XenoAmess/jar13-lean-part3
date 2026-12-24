module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01929To01941
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01941To01953
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01953To01965
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01965To01977
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01977To01989
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01989To02001

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01937To02001

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01937To01945

def models : List (Nat × Rows) := [(835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01937.rows), (865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01938.rows), (918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01939.rows), (933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01940.rows), (950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01941.rows), (966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01942.rows), (989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01943.rows), (998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01944.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01944.first_cover

end Block01937To01945

namespace Block01945To01953

def models : List (Nat × Rows) := [(1025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01945.rows), (1027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01946.rows), (1049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01947.rows), (1209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01948.rows), (1266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01949.rows), (1301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01950.rows), (1365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01951.rows), (1382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01952.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01952.first_cover

end Block01945To01953

namespace Block01953To01961

def models : List (Nat × Rows) := [(1390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01953.rows), (1422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01954.rows), (1455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01955.rows), (1480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01956.rows), (1481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01957.rows), (1598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01958.rows), (1612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01959.rows), (2378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01960.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01960.first_cover

end Block01953To01961

namespace Block01961To01969

def models : List (Nat × Rows) := [(2413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01961.rows), (4443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01962.rows), (2815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01963.rows), (9232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01964.rows), (9921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01965.rows), (2596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01966.rows), (2597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01967.rows), (2603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01968.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01968.first_cover

end Block01961To01969

namespace Block01969To01977

def models : List (Nat × Rows) := [(2632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01969.rows), (2633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01970.rows), (2680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01971.rows), (2719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01972.rows), (2785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01973.rows), (2814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01974.rows), (2950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01975.rows), (2953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01976.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01976.first_cover

end Block01969To01977

namespace Block01977To01985

def models : List (Nat × Rows) := [(2957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01977.rows), (3078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01978.rows), (3248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01979.rows), (3257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01980.rows), (3378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01981.rows), (3595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01982.rows), (3609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01983.rows), (3838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01984.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01984.first_cover

end Block01977To01985

namespace Block01985To01993

def models : List (Nat × Rows) := [(3848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01985.rows), (4621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01986.rows), (4630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01987.rows), (6436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01988.rows), (6517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01989.rows), (6532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01990.rows), (6576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01991.rows), (6624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01992.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01992.first_cover

end Block01985To01993

namespace Block01993To02001

def models : List (Nat × Rows) := [(6638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01993.rows), (6663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01994.rows), (6675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01995.rows), (6676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01996.rows), (6747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01997.rows), (6821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01998.rows), (6824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01999.rows), (6864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02000.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02000.first_cover

end Block01993To02001


def models : List (Nat × Rows) := (((Block01937To01945.models ++ Block01945To01953.models) ++ (Block01953To01961.models ++ Block01961To01969.models)) ++ ((Block01969To01977.models ++ Block01977To01985.models) ++ (Block01985To01993.models ++ Block01993To02001.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01937To01945.indexed_dispositions Block01945To01953.indexed_dispositions) (DispositionBank.append Block01953To01961.indexed_dispositions Block01961To01969.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01969To01977.indexed_dispositions Block01977To01985.indexed_dispositions) (DispositionBank.append Block01985To01993.indexed_dispositions Block01993To02001.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01937To02001
