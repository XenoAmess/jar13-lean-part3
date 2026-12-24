module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1656

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1268⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1268⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1268⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1268⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1268]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1268) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1268) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 596) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 276) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 116) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1268 := by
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

end Chunk1656

namespace Chunk1657

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1269]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1269) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1269) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 597) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 277) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 117) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1269 := by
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

end Chunk1657

namespace Chunk1658

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1270⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1270⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1270⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 640], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1270⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1270]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1270) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1270) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 598) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 278) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 118) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1270 := by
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

end Chunk1658

namespace Chunk1659

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1271⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1271⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1271⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1271⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1271]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1271) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1271) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 599) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 279) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 119) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1271 := by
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

end Chunk1659

namespace Chunk1660

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1272⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1272⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1272⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1272⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1272]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1272) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1272) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 600) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 280) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 120) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1272 := by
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

end Chunk1660

namespace Chunk1661

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1273⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1273⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1273⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1273⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1273]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1273) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1273) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 601) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 281) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 121) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1273 := by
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

end Chunk1661

namespace Chunk1662

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1274⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1274⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1274⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1274⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1274⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1274⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1274]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1274) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1274) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 602) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 282) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 122) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1274 := by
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

end Chunk1662

namespace Chunk1663

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1275⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1275⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1275⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1275⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1275⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1275⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1275⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1275⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1275]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1275) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1275) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 603) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 283) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 123) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1275 := by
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

end Chunk1663

namespace Chunk1664

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1276⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1276⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1276]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1276) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1276) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 604) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 284) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 124) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1276 := by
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

end Chunk1664

namespace Chunk1665

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1277⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1277⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1277⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1277⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1277⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1277⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1277]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1277) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1277) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 605) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 285) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 125) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1277 := by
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

end Chunk1665

namespace Chunk1666

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1278⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1278⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1278]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1278) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1278) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 606) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 286) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 126) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1278 := by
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

end Chunk1666

namespace Chunk1667

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1279⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1279⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1279⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1279]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1279) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1279) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 607) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 287) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 127) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1279 := by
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

end Chunk1667

namespace Chunk1668

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1280⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1280⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1280⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 896], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1280⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1280⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1280]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1280) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1280) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 608) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 288) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 128) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 32) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1280 := by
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

end Chunk1668

namespace Chunk1669

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1281⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1281⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1281⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1281⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1281⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1281⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1281⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1281⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1281]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1281) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1281) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 609) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 289) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 129) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 33) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1281 := by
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

end Chunk1669

namespace Chunk1670

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 912], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 928], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 960], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1282⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1282⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1282]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1282) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1282) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 610) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 290) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 130) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 34) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1282 := by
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

end Chunk1670

namespace Chunk1671

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1283⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1283⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1283]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1283) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1283) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 611) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 291) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 131) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 35) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1283 := by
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

end Chunk1671

namespace Chunk1672

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1284⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 944], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1284⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 976], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1284⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 992], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1284⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1284⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1284⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1284⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1284⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1284]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1284) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1284) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 612) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 292) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 132) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 36) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1284 := by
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

end Chunk1672

namespace Chunk1673

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1285⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1285⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1285⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1285⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 1285⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1285]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1285) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1285) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 613) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 293) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 133) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 37) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1285 := by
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

end Chunk1673

namespace Chunk1674

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1286⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1286⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 1286⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1286]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1286) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1286) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 614) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 294) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 134) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 38) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1286 := by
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

end Chunk1674

namespace Chunk1675

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1287⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2312, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1287⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1287]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1287) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1287) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 615) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 295) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 135) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 39) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1287 := by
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

end Chunk1675

namespace Chunk1676

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1288⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1320], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1288⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1352], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1288⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1416], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1288⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2328, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1288⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2328, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1288⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1288]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1288) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1288) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 616) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 296) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 136) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 40) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1288 := by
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

end Chunk1676

namespace Chunk1677

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1368], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1384], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1432], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1448], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1480], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1289⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1289⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1289⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1289⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1289]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1289) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1289) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 617) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 297) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 137) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 41) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1289 := by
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

end Chunk1677

namespace Chunk1678

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1290⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1290⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1496], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1290⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1512], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1290⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1290⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1290⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1290⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1290⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1290]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1290) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1290) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 618) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 298) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 138) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 42) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1290 := by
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

end Chunk1678

namespace Chunk1679

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1291⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1291⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1291⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1291⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1291⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1291⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1291]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1291) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1291) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 619) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 299) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 139) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 43) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexLeft modelLeaf40Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1291 := by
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

end Chunk1679

#print axioms Chunk1656.target_located
#print axioms Chunk1656.route_verified
#print axioms Chunk1657.target_located
#print axioms Chunk1657.route_verified
#print axioms Chunk1658.target_located
#print axioms Chunk1658.route_verified
#print axioms Chunk1659.target_located
#print axioms Chunk1659.route_verified
#print axioms Chunk1660.target_located
#print axioms Chunk1660.route_verified
#print axioms Chunk1661.target_located
#print axioms Chunk1661.route_verified
#print axioms Chunk1662.target_located
#print axioms Chunk1662.route_verified
#print axioms Chunk1663.target_located
#print axioms Chunk1663.route_verified
#print axioms Chunk1664.target_located
#print axioms Chunk1664.route_verified
#print axioms Chunk1665.target_located
#print axioms Chunk1665.route_verified
#print axioms Chunk1666.target_located
#print axioms Chunk1666.route_verified
#print axioms Chunk1667.target_located
#print axioms Chunk1667.route_verified
#print axioms Chunk1668.target_located
#print axioms Chunk1668.route_verified
#print axioms Chunk1669.target_located
#print axioms Chunk1669.route_verified
#print axioms Chunk1670.target_located
#print axioms Chunk1670.route_verified
#print axioms Chunk1671.target_located
#print axioms Chunk1671.route_verified
#print axioms Chunk1672.target_located
#print axioms Chunk1672.route_verified
#print axioms Chunk1673.target_located
#print axioms Chunk1673.route_verified
#print axioms Chunk1674.target_located
#print axioms Chunk1674.route_verified
#print axioms Chunk1675.target_located
#print axioms Chunk1675.route_verified
#print axioms Chunk1676.target_located
#print axioms Chunk1676.route_verified
#print axioms Chunk1677.target_located
#print axioms Chunk1677.route_verified
#print axioms Chunk1678.target_located
#print axioms Chunk1678.route_verified
#print axioms Chunk1679.target_located
#print axioms Chunk1679.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
