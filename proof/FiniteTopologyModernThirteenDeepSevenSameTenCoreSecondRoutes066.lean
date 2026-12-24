module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1584

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1198]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1198) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1198) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 526) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 206) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 46) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 46) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1198 := by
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

end Chunk1584

namespace Chunk1585

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1199⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1199⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1199⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1199]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1199) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1199) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 527) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 207) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 47) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 47) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1199 := by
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

end Chunk1585

namespace Chunk1586

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 392]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 400], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 416], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 448], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 1200⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1200⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1200⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1200]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1200) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1200) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 528) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 208) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 48) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 48) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1200 := by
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

end Chunk1586

namespace Chunk1587

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 408]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 424], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 432], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 456], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 464], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 480], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 680], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 688], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 712], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 720], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 736], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 1201⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1201⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1201⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1201⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1201]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1201) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1201) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 529) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 209) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 49) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 49) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1201 := by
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

end Chunk1587

namespace Chunk1588

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 440]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 440], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 472], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 488], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 496], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 696], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 728], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 744], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 752], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]⟩, 1202⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1202⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1202⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 376, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1202⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1202]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1202) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1202) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 530) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 210) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 50) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 50) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1202 := by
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

end Chunk1588

namespace Chunk1589

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1203⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1203⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1203⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 504, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1203⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1203]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1203) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1203) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 531) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 211) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 51) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 51) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1203 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1589

namespace Chunk1590

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1204⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1204⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1204⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 768, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1204⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1204]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1204) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1204) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 532) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 212) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 52) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 52) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1204 := by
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

end Chunk1590

namespace Chunk1591

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1205⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1205⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1205⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1205⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1205⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1205⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1205]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1205) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1205) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 533) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 213) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 53) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 53) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1205 := by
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

end Chunk1591

namespace Chunk1592

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1206⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1206⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1206⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1206⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1206]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1206) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1206) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 534) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 214) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 54) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 54) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1206 := by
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

end Chunk1592

namespace Chunk1593

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1207⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1207⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1207⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1207⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1207⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1207⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1207]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1207) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1207) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 535) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 215) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 55) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 55) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1207 := by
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

end Chunk1593

namespace Chunk1594

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1208⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1208⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1208]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1208) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1208) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 536) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 216) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 56) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 56) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1208 := by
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

end Chunk1594

namespace Chunk1595

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1209⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1209⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1209]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1209) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1209) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 537) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 217) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 57) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 57) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1209 := by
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

end Chunk1595

namespace Chunk1596

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1210⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1210⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1210⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1210⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1210⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1210⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1210]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1210) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1210) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 538) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 218) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 58) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 58) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1210 := by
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

end Chunk1596

namespace Chunk1597

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 936], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 944], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 968], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 976], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 992], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1211⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1211⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1211⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1211⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1211]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1211) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1211) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 539) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 219) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 59) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 59) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1211 := by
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

end Chunk1597

namespace Chunk1598

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 952], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1212⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 984], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1212⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1000], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1212⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1008], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1212⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1212⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1212⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1212⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1212⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1212]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1212) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1212) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 540) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 220) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 60) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 60) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1212 := by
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

end Chunk1598

namespace Chunk1599

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2168, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1213]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1213) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1213) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 541) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 221) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 61) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 61) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1213 := by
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

end Chunk1599

namespace Chunk1600

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1214⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1214⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1214⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1214⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1214]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1214) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1214) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 542) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 222) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 62) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 62) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1214 := by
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

end Chunk1600

namespace Chunk1601

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1215]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1215) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1215) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 543) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 223) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 63) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 63) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1215 := by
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

end Chunk1601

namespace Chunk1602

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1216⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1216⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1216⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1216⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1216]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1216) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1216) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 544) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 224) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 64) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 64) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1216 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1602

namespace Chunk1603

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1217]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1217) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1217) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 545) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 225) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 65) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 65) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1217 := by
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

end Chunk1603

namespace Chunk1604

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1218]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1218) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1218) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 546) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 226) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 66) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 66) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1218 := by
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

end Chunk1604

namespace Chunk1605

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1219]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1219) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1219) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 547) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 227) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 67) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 67) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1219 := by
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

end Chunk1605

namespace Chunk1606

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1220]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1220) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1220) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 548) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 228) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 68) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 68) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1220 := by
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

end Chunk1606

namespace Chunk1607

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1221]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1221) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1221) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 549) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 229) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 69) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 69) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1221 := by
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

end Chunk1607

#print axioms Chunk1584.target_located
#print axioms Chunk1584.route_verified
#print axioms Chunk1585.target_located
#print axioms Chunk1585.route_verified
#print axioms Chunk1586.target_located
#print axioms Chunk1586.route_verified
#print axioms Chunk1587.target_located
#print axioms Chunk1587.route_verified
#print axioms Chunk1588.target_located
#print axioms Chunk1588.route_verified
#print axioms Chunk1589.target_located
#print axioms Chunk1589.route_verified
#print axioms Chunk1590.target_located
#print axioms Chunk1590.route_verified
#print axioms Chunk1591.target_located
#print axioms Chunk1591.route_verified
#print axioms Chunk1592.target_located
#print axioms Chunk1592.route_verified
#print axioms Chunk1593.target_located
#print axioms Chunk1593.route_verified
#print axioms Chunk1594.target_located
#print axioms Chunk1594.route_verified
#print axioms Chunk1595.target_located
#print axioms Chunk1595.route_verified
#print axioms Chunk1596.target_located
#print axioms Chunk1596.route_verified
#print axioms Chunk1597.target_located
#print axioms Chunk1597.route_verified
#print axioms Chunk1598.target_located
#print axioms Chunk1598.route_verified
#print axioms Chunk1599.target_located
#print axioms Chunk1599.route_verified
#print axioms Chunk1600.target_located
#print axioms Chunk1600.route_verified
#print axioms Chunk1601.target_located
#print axioms Chunk1601.route_verified
#print axioms Chunk1602.target_located
#print axioms Chunk1602.route_verified
#print axioms Chunk1603.target_located
#print axioms Chunk1603.route_verified
#print axioms Chunk1604.target_located
#print axioms Chunk1604.route_verified
#print axioms Chunk1605.target_located
#print axioms Chunk1605.route_verified
#print axioms Chunk1606.target_located
#print axioms Chunk1606.route_verified
#print axioms Chunk1607.target_located
#print axioms Chunk1607.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
