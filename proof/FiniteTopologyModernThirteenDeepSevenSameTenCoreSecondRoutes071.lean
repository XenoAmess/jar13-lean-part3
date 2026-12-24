module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1704

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1315⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1315⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 1315⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1315]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1315) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1315) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 643) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 323) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 163) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 67) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1315 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1704

namespace Chunk1705

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1316]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1316) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1316) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 644) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 324) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 164) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 68) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1316 := by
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

end Chunk1705

namespace Chunk1706

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1317⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 832], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1317⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 896], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1317⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 1317⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1317]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1317) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1317) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 645) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 325) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 165) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 69) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1317 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1706

namespace Chunk1707

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 816], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 840], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 848], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 904], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 912], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 1318⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1318]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1318) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1318) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 646) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 326) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 166) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 70) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1318 := by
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

end Chunk1707

namespace Chunk1708

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 1318⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1318]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1318) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1318) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 646) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 326) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 166) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 70) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1318 := by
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

end Chunk1708

namespace Chunk1709

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1319⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1319⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1319⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1319]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1319) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1319) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 647) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 327) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 167) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 71) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1319 := by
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

end Chunk1709

namespace Chunk1710

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1320⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 928], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1320⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 960], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1320⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 1320⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1320]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1320) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1320) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 648) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 328) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 168) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 72) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1320 := by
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

end Chunk1710

namespace Chunk1711

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 936], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 944], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 968], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 976], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 1321⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1321]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1321) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1321) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 649) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 329) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 169) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 73) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1321 := by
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

end Chunk1711

namespace Chunk1712

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 1321⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1321]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1321) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1321) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 649) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 329) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 169) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 73) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1321 := by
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

end Chunk1712

namespace Chunk1713

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1322⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1322⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 1322⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1322]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1322) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1322) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 650) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 330) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 170) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 74) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1322 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1713

namespace Chunk1714

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1323⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1323⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 1323⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1323]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1323) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1323) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 651) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 331) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 171) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 75) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1323 := by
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

end Chunk1714

namespace Chunk1715

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1324⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1324⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 1324⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1324]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1324) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1324) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 652) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 332) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 172) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 76) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1324 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1715

namespace Chunk1716

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1325⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2328, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1325⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1325]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1325) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1325) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 653) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 333) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 173) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 77) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1325 := by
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

end Chunk1716

namespace Chunk1717

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1326⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1368], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1326⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1432], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1326⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1326⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1326⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1326⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1326]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1326) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1326) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 654) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 334) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 174) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 78) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1326 := by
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

end Chunk1717

namespace Chunk1718

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1327⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1327⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1496], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1327⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1327⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1327]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1327) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1327) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 655) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 335) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 175) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 79) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1327 := by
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

end Chunk1718

namespace Chunk1719

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1328⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1328⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1328]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1328) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1328) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 656) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 336) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 176) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 80) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1328 := by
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

end Chunk1719

namespace Chunk1720

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2840, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2840, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1329]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1329) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1329) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 657) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 337) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 177) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 81) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1329 := by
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

end Chunk1720

namespace Chunk1721

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1880], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1330⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1944], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1330⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1330⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1330]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1330) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1330) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 658) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 338) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 178) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 82) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1330 := by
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

end Chunk1721

namespace Chunk1722

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1331⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1331⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 2008], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1331⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 1331⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1331]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1331) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1331) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 659) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 339) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 179) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 83) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1331 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1722

namespace Chunk1723

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1332⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1332]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1332) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1332) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 660) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 340) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 180) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 84) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1332 := by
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

end Chunk1723

namespace Chunk1724

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 344]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 360], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 368], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 424], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 432], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 1333⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1333]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1333) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1333) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 661) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 341) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 181) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 85) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1333 := by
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

end Chunk1724

namespace Chunk1725

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1334⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1334⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1334⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1334⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1334⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1334⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1334]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1334) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1334) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 662) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 342) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 182) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 86) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1334 := by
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

end Chunk1725

namespace Chunk1726

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 456]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1335⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 464], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1335⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 480], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1335⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1335]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1335) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1335) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 663) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 343) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 183) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 87) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1335 := by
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

end Chunk1726

namespace Chunk1727

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 472]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1336⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 488], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1336⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 496], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1336⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1336⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1336]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1336) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1336) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 664) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 344) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexRight modelSplit36_39Length (i := 184) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexRight modelLeaf39Length (i := 88) (by decide)]
  unfold modelSplit40_42
  rw [modelIndexRight modelLeaf40Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1336 := by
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

end Chunk1727

#print axioms Chunk1704.target_located
#print axioms Chunk1704.route_verified
#print axioms Chunk1705.target_located
#print axioms Chunk1705.route_verified
#print axioms Chunk1706.target_located
#print axioms Chunk1706.route_verified
#print axioms Chunk1707.target_located
#print axioms Chunk1707.route_verified
#print axioms Chunk1708.target_located
#print axioms Chunk1708.route_verified
#print axioms Chunk1709.target_located
#print axioms Chunk1709.route_verified
#print axioms Chunk1710.target_located
#print axioms Chunk1710.route_verified
#print axioms Chunk1711.target_located
#print axioms Chunk1711.route_verified
#print axioms Chunk1712.target_located
#print axioms Chunk1712.route_verified
#print axioms Chunk1713.target_located
#print axioms Chunk1713.route_verified
#print axioms Chunk1714.target_located
#print axioms Chunk1714.route_verified
#print axioms Chunk1715.target_located
#print axioms Chunk1715.route_verified
#print axioms Chunk1716.target_located
#print axioms Chunk1716.route_verified
#print axioms Chunk1717.target_located
#print axioms Chunk1717.route_verified
#print axioms Chunk1718.target_located
#print axioms Chunk1718.route_verified
#print axioms Chunk1719.target_located
#print axioms Chunk1719.route_verified
#print axioms Chunk1720.target_located
#print axioms Chunk1720.route_verified
#print axioms Chunk1721.target_located
#print axioms Chunk1721.route_verified
#print axioms Chunk1722.target_located
#print axioms Chunk1722.route_verified
#print axioms Chunk1723.target_located
#print axioms Chunk1723.route_verified
#print axioms Chunk1724.target_located
#print axioms Chunk1724.route_verified
#print axioms Chunk1725.target_located
#print axioms Chunk1725.route_verified
#print axioms Chunk1726.target_located
#print axioms Chunk1726.route_verified
#print axioms Chunk1727.target_located
#print axioms Chunk1727.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
