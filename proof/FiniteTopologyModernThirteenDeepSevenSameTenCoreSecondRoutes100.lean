module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2400

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1931⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1931⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1931⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1931⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1931]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1931) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 587) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 587) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 267) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 107) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1931 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2400

namespace Chunk2401

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1932⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1932⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1932⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1932]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1932) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 588) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 588) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 268) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 108) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1932 := by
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

end Chunk2401

namespace Chunk2402

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1933⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1933⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 256, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1933⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1933⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1933]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1933) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 589) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 589) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 269) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 109) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1933 := by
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

end Chunk2402

namespace Chunk2403

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1934⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1934⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 264, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1934⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1934⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1934⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1934]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1934) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 590) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 590) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 270) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 110) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1934 := by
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

end Chunk2403

namespace Chunk2404

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1935⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 280, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1935⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1935]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1935) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 591) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 591) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 271) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 111) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1935 := by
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

end Chunk2404

namespace Chunk2405

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1935⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1935]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1935) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 591) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 591) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 271) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 111) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1935 := by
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

end Chunk2405

namespace Chunk2406

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1936⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 312, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1936⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1936]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1936) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 592) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 592) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 272) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 112) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1936 := by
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

end Chunk2406

namespace Chunk2407

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1936⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1936]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1936) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 592) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 592) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 272) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 112) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1936 := by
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

end Chunk2407

namespace Chunk2408

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1937⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1937⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 376, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1937⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1937⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1937⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1937]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1937) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 593) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 593) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 273) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 113) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1937 := by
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

end Chunk2408

namespace Chunk2409

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1938⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1938⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 2048, 504, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 1938⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1938⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1938]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1938) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 594) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 594) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 274) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 114) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1938 := by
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

end Chunk2409

namespace Chunk2410

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1939⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1939⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1939⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1939⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1939]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1939) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 595) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 595) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 275) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 115) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1939 := by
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

end Chunk2410

namespace Chunk2411

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1940⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1940⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1940⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1940⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1940⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1940]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1940) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 596) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 596) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 276) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 116) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1940 := by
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

end Chunk2411

namespace Chunk2412

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1941⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1941⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1941]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1941) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 597) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 597) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 277) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 117) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1941 := by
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

end Chunk2412

namespace Chunk2413

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1941⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1941]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1941) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 597) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 597) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 277) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 117) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1941 := by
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

end Chunk2413

namespace Chunk2414

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1942⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1942⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 856], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 872], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 880], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1942]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1942) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 598) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 598) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 278) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 118) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1942 := by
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

end Chunk2414

namespace Chunk2415

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 920], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 936], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 944], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 968], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 976], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 992], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1942⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1942]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1942) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 598) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 598) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 278) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 118) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1942 := by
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

end Chunk2415

namespace Chunk2416

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1943⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1008], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1943⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1943⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1943⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 952], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 984], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1000], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1008], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1943⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1943]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1943) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 599) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 599) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 279) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 119) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1943 := by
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

end Chunk2416

namespace Chunk2417

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1944⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2304, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1944⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 2048, 0, 2304, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 11, 8]⟩, 1944⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1944⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1944]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1944) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 600) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 600) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 280) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 120) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1944 := by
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

end Chunk2417

namespace Chunk2418

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1296], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1312], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1344], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1408], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1945⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2312, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1945⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 2048, 0, 2312, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 11, 8]⟩, 1945⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1288], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1296], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1312], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1344], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1945⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1408], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1945⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1945]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1945) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 601) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 601) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 281) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 121) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1945 := by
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

end Chunk2418

namespace Chunk2419

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1320], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1328], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1352], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1360], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1376], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1416], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1424], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1440], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1472], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2328, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1946⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 2048, 0, 2328, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 11, 8]⟩, 1946⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1320], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1328], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1352], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1946]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1946) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 602) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 602) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 282) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 122) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1946 := by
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

end Chunk2419

namespace Chunk2420

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1360], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1376], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1416], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1424], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1440], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1472], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1946⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1946]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1946) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 602) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 602) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 282) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 122) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1946 := by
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

end Chunk2420

namespace Chunk2421

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1368], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1384], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1392], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1432], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1448], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1456], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1480], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1488], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1504], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1947⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 2048, 0, 2360, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 11, 8]⟩, 1947⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1336], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1368], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1384], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1392], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1947]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1947) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 603) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 603) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 283) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 123) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1947 := by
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

end Chunk2421

namespace Chunk2422

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1432], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1448], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1456], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1480], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1488], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1504], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1947⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1947]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1947) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 603) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 603) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 283) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 123) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1947 := by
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

end Chunk2422

namespace Chunk2423

def targetRow : Rows := [2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1948⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1496], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1512], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1520], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1948⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 248, 0, 0, 0, 0, 0, 2048, 0, 2424, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 11, 8]⟩, 1948⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1400], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1464], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1496], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1512], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1520], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1948]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1948) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 604) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 604) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 284) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 124) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexLeft modelLeaf60Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1948 := by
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

end Chunk2423

#print axioms Chunk2400.target_located
#print axioms Chunk2400.route_verified
#print axioms Chunk2401.target_located
#print axioms Chunk2401.route_verified
#print axioms Chunk2402.target_located
#print axioms Chunk2402.route_verified
#print axioms Chunk2403.target_located
#print axioms Chunk2403.route_verified
#print axioms Chunk2404.target_located
#print axioms Chunk2404.route_verified
#print axioms Chunk2405.target_located
#print axioms Chunk2405.route_verified
#print axioms Chunk2406.target_located
#print axioms Chunk2406.route_verified
#print axioms Chunk2407.target_located
#print axioms Chunk2407.route_verified
#print axioms Chunk2408.target_located
#print axioms Chunk2408.route_verified
#print axioms Chunk2409.target_located
#print axioms Chunk2409.route_verified
#print axioms Chunk2410.target_located
#print axioms Chunk2410.route_verified
#print axioms Chunk2411.target_located
#print axioms Chunk2411.route_verified
#print axioms Chunk2412.target_located
#print axioms Chunk2412.route_verified
#print axioms Chunk2413.target_located
#print axioms Chunk2413.route_verified
#print axioms Chunk2414.target_located
#print axioms Chunk2414.route_verified
#print axioms Chunk2415.target_located
#print axioms Chunk2415.route_verified
#print axioms Chunk2416.target_located
#print axioms Chunk2416.route_verified
#print axioms Chunk2417.target_located
#print axioms Chunk2417.route_verified
#print axioms Chunk2418.target_located
#print axioms Chunk2418.route_verified
#print axioms Chunk2419.target_located
#print axioms Chunk2419.route_verified
#print axioms Chunk2420.target_located
#print axioms Chunk2420.route_verified
#print axioms Chunk2421.target_located
#print axioms Chunk2421.route_verified
#print axioms Chunk2422.target_located
#print axioms Chunk2422.route_verified
#print axioms Chunk2423.target_located
#print axioms Chunk2423.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
