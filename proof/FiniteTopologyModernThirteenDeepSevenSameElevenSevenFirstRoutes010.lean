module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0240

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1680]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 229⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 229⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 229⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 229⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 229⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 229⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 229⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 229⟩, #v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 229⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 229⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 229⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11]⟩, 229⟩, #v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[229]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 229) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 229) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 229) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 229) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 37) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 37) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 229 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0240

namespace Chunk0241

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1712]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 230⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 230⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 230⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 230⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 230⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 230⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[230]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 230) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 230) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 230) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 230) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 38) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 38) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 230 := by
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

end Chunk0241

namespace Chunk0242

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 231⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 231⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[231]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 231) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 231) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 231) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 231) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 39) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 39) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 231 := by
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

end Chunk0242

namespace Chunk0243

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 232⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 232⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 232⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 232⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 232⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[232]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 232) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 232) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 232) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 232) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 40) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 40) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 232 := by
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

end Chunk0243

namespace Chunk0244

def targetRow : Rows := [1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 233⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 233⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 233⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 233⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 233⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 233⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[233]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 233) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 233) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 233) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 233) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 41) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 41) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 233 := by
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

end Chunk0244

namespace Chunk0245

def targetRow : Rows := [1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 234⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 234⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 234⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 234⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[234]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 234) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 234) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 234) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 234) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 42) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 42) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 234 := by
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

end Chunk0245

namespace Chunk0246

def targetRow : Rows := [1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 235⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 235⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3824, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 235⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3824, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 235⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[3824, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 235⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 235⟩, #v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[235]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 235) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 235) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 235) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 235) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 43) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 43) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 235 := by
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

end Chunk0246

namespace Chunk0247

def targetRow : Rows := [1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 236⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3824, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 236⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3824, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 236⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[236]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 236) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 236) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 236) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 236) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 44) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 44) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 236 := by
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

end Chunk0247

namespace Chunk0248

def targetRow : Rows := [1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 237⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 237⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[3824, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 237⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3824, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 237⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[3824, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 237⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 237⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[237]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 237) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 237) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 237) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 237) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 45) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 45) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 237 := by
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

end Chunk0248

namespace Chunk0249

def targetRow : Rows := [1776, 3952, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 3952, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 238⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 4016, 4032, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 238⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]), (⟨[3824, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 238⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3824, 1904, 4016, 4032, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 11, 7, 9, 10, 8]⟩, 238⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 11, 9, 10, 7]), (⟨[3824, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 238⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 3952, 1968, 4032, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[1, 2, 0, 3, 4, 5, 11, 6, 7, 9, 10, 8]⟩, 238⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 11, 9, 10, 6])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[238]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 238) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 238) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 238) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 238) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 46) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 46) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 238 := by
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

end Chunk0249

namespace Chunk0250

def targetRow : Rows := [1776, 3952, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 3952, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 239⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 239⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[3824, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 239⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3824, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 239⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[3824, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 239⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 239⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[239]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 239) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 239) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 239) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 239) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 47) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 47) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 239 := by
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

end Chunk0250

namespace Chunk0251

def targetRow : Rows := [1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 240⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 240⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 240⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 240⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[240]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 240) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 240) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 240) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 240) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 48) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 48) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 240 := by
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

end Chunk0251

namespace Chunk0252

def targetRow : Rows := [1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[241]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 241) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 241) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 241) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 241) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 49) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 49) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 241 := by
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

end Chunk0252

namespace Chunk0253

def targetRow : Rows := [1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1905]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1905], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 242⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1970], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 242⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2004], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 242⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2024], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 242⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[1, 2, 3, 11, 7, 4, 5, 6, 8, 9, 10, 0]⟩, 242⟩, #v[11, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 3]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[1, 2, 11, 3, 4, 7, 5, 6, 8, 9, 10, 0]⟩, 242⟩, #v[11, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 2]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[1, 11, 2, 3, 4, 5, 7, 6, 8, 9, 10, 0]⟩, 242⟩, #v[11, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 1]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 242⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[242]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 242) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 242) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 242) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 242) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 50) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 50) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 242 := by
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

end Chunk0253

namespace Chunk0254

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 243⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 243⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 243⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 243⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[243]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 243) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 243) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 243) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 243) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 51) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 51) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 243 := by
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

end Chunk0254

namespace Chunk0255

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 244⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 244⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 244⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 244⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 244⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]⟩, 244⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 244⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[244]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 244) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 244) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 244) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 244) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 52) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 52) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 244 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0255

namespace Chunk0256

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 245⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 245⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 245⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 245⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 245⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 245⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 245⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]⟩, 245⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]⟩, 245⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 245⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 8, 9, 10, 11]⟩, 245⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]⟩, 245⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[245]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 245) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 245) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 245) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 245) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 53) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 53) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 245 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0256

namespace Chunk0257

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 246⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 246⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 246⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 246⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[246]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 246) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 246) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 246) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 246) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 54) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 54) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 246 := by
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

end Chunk0257

namespace Chunk0258

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 247⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 247⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 247⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 247⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 247⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 247⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 247⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 247⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 247⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 247⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 247⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 247⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[247]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 247) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 247) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 247) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 247) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 55) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 55) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 247 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0258

namespace Chunk0259

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 248⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 248⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 248⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 248⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 248⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[248]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 248) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 248) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 248) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 248) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 56) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 56) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 248 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0259

namespace Chunk0260

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 9, 10, 8, 11]⟩, 248⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 248⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 248⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 9, 8, 10, 11]⟩, 248⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 248⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 9, 10, 8, 11]⟩, 248⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 9, 10, 8, 11]⟩, 248⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 248⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]⟩, 248⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 248⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 248⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 9, 8, 10, 11]⟩, 248⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[248]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 248) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 248) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 248) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 248) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 56) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 56) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 248 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0260

namespace Chunk0261

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 9, 8, 10, 11]⟩, 248⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 248⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 9, 10, 8, 11]⟩, 248⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 9, 10, 8, 11]⟩, 248⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[248]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 248) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 248) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 248) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 248) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 56) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 56) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 248 := by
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

end Chunk0261

namespace Chunk0262

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 352]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 249⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 249⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 249⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 249⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 249⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 249⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 249⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 249⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 249⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 249⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 249⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 249⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 249⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 249⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 249⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 249⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[249]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 249) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 249) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 249) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 249) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 57) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 57) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 249 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0262

namespace Chunk0263

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 352]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11]⟩, 249⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11]⟩, 249⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 249⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]⟩, 249⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]⟩, 249⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 249⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 9, 8, 10, 11]⟩, 249⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 9, 8, 10, 11]⟩, 249⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 249⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 9, 10, 8, 11]⟩, 249⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 9, 10, 8, 11]⟩, 249⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 249⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 8, 9, 10, 11]⟩, 249⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]⟩, 249⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 249⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 9, 8, 10, 11]⟩, 249⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[249]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 249) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 249) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 249) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 249) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 57) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 57) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 249 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0263

#print axioms Chunk0240.target_located
#print axioms Chunk0240.route_verified
#print axioms Chunk0241.target_located
#print axioms Chunk0241.route_verified
#print axioms Chunk0242.target_located
#print axioms Chunk0242.route_verified
#print axioms Chunk0243.target_located
#print axioms Chunk0243.route_verified
#print axioms Chunk0244.target_located
#print axioms Chunk0244.route_verified
#print axioms Chunk0245.target_located
#print axioms Chunk0245.route_verified
#print axioms Chunk0246.target_located
#print axioms Chunk0246.route_verified
#print axioms Chunk0247.target_located
#print axioms Chunk0247.route_verified
#print axioms Chunk0248.target_located
#print axioms Chunk0248.route_verified
#print axioms Chunk0249.target_located
#print axioms Chunk0249.route_verified
#print axioms Chunk0250.target_located
#print axioms Chunk0250.route_verified
#print axioms Chunk0251.target_located
#print axioms Chunk0251.route_verified
#print axioms Chunk0252.target_located
#print axioms Chunk0252.route_verified
#print axioms Chunk0253.target_located
#print axioms Chunk0253.route_verified
#print axioms Chunk0254.target_located
#print axioms Chunk0254.route_verified
#print axioms Chunk0255.target_located
#print axioms Chunk0255.route_verified
#print axioms Chunk0256.target_located
#print axioms Chunk0256.route_verified
#print axioms Chunk0257.target_located
#print axioms Chunk0257.route_verified
#print axioms Chunk0258.target_located
#print axioms Chunk0258.route_verified
#print axioms Chunk0259.target_located
#print axioms Chunk0259.route_verified
#print axioms Chunk0260.target_located
#print axioms Chunk0260.route_verified
#print axioms Chunk0261.target_located
#print axioms Chunk0261.route_verified
#print axioms Chunk0262.target_located
#print axioms Chunk0262.route_verified
#print axioms Chunk0263.target_located
#print axioms Chunk0263.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
