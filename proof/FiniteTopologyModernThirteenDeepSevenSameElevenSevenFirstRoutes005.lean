module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0120

def targetRow : Rows := [1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 114⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 114⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 114⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 114⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[114]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 114) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 114) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 114) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 114) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 114) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 114 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0120

namespace Chunk0121

def targetRow : Rows := [1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 115⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 115⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 115⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 115⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 115⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 115⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 115⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 115⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[115]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 115) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 115) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 115) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 115) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 115) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 115 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0121

namespace Chunk0122

def targetRow : Rows := [1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 116⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 116⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 116⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 116⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[116]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 116) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 116) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 116) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 116) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 116) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 116 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0122

namespace Chunk0123

def targetRow : Rows := [1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 117⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 117⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[117]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 117) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 117) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 117) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 117) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 117) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 117 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0123

namespace Chunk0124

def targetRow : Rows := [1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 118⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 118⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 118⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 118⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[118]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 118) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 118) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 118) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 118) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 118) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 118 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0124

namespace Chunk0125

def targetRow : Rows := [1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 119⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 119⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 119⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[119]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 119) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 119) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 119) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 119) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 119) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 119 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0125

namespace Chunk0126

def targetRow : Rows := [1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 120⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 120⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 120⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[120]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 120) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 120) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 120) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 120) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 120) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 120 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0126

namespace Chunk0127

def targetRow : Rows := [1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 121⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[121]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 121) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 121) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 121) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 121) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 121) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 121 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0127

namespace Chunk0128

def targetRow : Rows := [1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1521]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1521], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 122⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1778], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 122⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1908], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 122⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 2, 11, 3, 4, 5, 6, 9, 7, 8, 10, 0]⟩, 122⟩, #v[11, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 2]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 9, 8, 10, 0]⟩, 122⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 1]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 122⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[122]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 122) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 122) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 122) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 122) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 122) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 122 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0128

namespace Chunk0129

def targetRow : Rows := [1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 123⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 123⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[123]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 123) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 123) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 123) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 123) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 123) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 123 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0129

namespace Chunk0130

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 124⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[124]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 124) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 124) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 124) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 124) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 124) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 124 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0130

namespace Chunk0131

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 125⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 125⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 125⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[125]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 125) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 125) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 125) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 125) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 125) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 125 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0131

namespace Chunk0132

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 126⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 126⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 126⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[126]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 126) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 126) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 126) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 126) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 126) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 126 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0132

namespace Chunk0133

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 127⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[127]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 127) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 127) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 127) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 127) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 127) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexLeft modelLeaf03Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 127 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0133

namespace Chunk0134

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 128⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[128]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 128) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 128) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 128) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 128) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 128) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 32) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 128 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0134

namespace Chunk0135

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1152]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 129⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 129⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 129⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[129]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 129) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 129) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 129) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 129) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 129) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 33) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 129 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0135

namespace Chunk0136

def targetRow : Rows := [1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1408]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 130⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 130⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 130⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[130]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 130) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 130) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 130) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 130) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 130) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 34) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 130 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0136

namespace Chunk0137

def targetRow : Rows := [1520, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 131⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 131⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[131]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 131) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 131) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 131) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 131) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 131) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 35) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 131 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0137

namespace Chunk0138

def targetRow : Rows := [1520, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 132⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[132]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 132) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 132) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 132) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 132) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 132) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 36) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 132 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0138

namespace Chunk0139

def targetRow : Rows := [1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 133⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 133⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[133]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 133) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 133) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 133) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 133) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 133) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 37) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 133 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0139

namespace Chunk0140

def targetRow : Rows := [1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 134⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 134⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 134⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 134⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 134⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 134⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 134⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 134⟩, #v[1, 2, 0, 3, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 134⟩, #v[1, 2, 0, 3, 6, 4, 5, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[134]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 134) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 134) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 134) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 134) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 134) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 38) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 134 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0140

namespace Chunk0141

def targetRow : Rows := [1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 135⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 135⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 135⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 135⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 135⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 135⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[2, 0, 1, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 135⟩, #v[1, 2, 0, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[2, 0, 1, 3, 6, 4, 5, 8, 9, 7, 10, 11]⟩, 135⟩, #v[1, 2, 0, 3, 5, 6, 4, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[135]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 135) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 135) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 135) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 135) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 135) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 39) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 135 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0141

namespace Chunk0142

def targetRow : Rows := [1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 136⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 136⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[136]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 136) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 136) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 136) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 136) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 136) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 40) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 136 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0142

namespace Chunk0143

def targetRow : Rows := [1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 137⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 137⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1520, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 137⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 137⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3568, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 1, 0, 3, 4, 5, 6, 9, 8, 7, 10, 11]⟩, 137⟩, #v[2, 1, 0, 3, 4, 5, 6, 9, 8, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[137]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 137) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 137) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 137) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 137) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 137) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 41) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 137 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk0143

#print axioms Chunk0120.target_located
#print axioms Chunk0120.route_verified
#print axioms Chunk0121.target_located
#print axioms Chunk0121.route_verified
#print axioms Chunk0122.target_located
#print axioms Chunk0122.route_verified
#print axioms Chunk0123.target_located
#print axioms Chunk0123.route_verified
#print axioms Chunk0124.target_located
#print axioms Chunk0124.route_verified
#print axioms Chunk0125.target_located
#print axioms Chunk0125.route_verified
#print axioms Chunk0126.target_located
#print axioms Chunk0126.route_verified
#print axioms Chunk0127.target_located
#print axioms Chunk0127.route_verified
#print axioms Chunk0128.target_located
#print axioms Chunk0128.route_verified
#print axioms Chunk0129.target_located
#print axioms Chunk0129.route_verified
#print axioms Chunk0130.target_located
#print axioms Chunk0130.route_verified
#print axioms Chunk0131.target_located
#print axioms Chunk0131.route_verified
#print axioms Chunk0132.target_located
#print axioms Chunk0132.route_verified
#print axioms Chunk0133.target_located
#print axioms Chunk0133.route_verified
#print axioms Chunk0134.target_located
#print axioms Chunk0134.route_verified
#print axioms Chunk0135.target_located
#print axioms Chunk0135.route_verified
#print axioms Chunk0136.target_located
#print axioms Chunk0136.route_verified
#print axioms Chunk0137.target_located
#print axioms Chunk0137.route_verified
#print axioms Chunk0138.target_located
#print axioms Chunk0138.route_verified
#print axioms Chunk0139.target_located
#print axioms Chunk0139.route_verified
#print axioms Chunk0140.target_located
#print axioms Chunk0140.route_verified
#print axioms Chunk0141.target_located
#print axioms Chunk0141.route_verified
#print axioms Chunk0142.target_located
#print axioms Chunk0142.route_verified
#print axioms Chunk0143.target_located
#print axioms Chunk0143.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
