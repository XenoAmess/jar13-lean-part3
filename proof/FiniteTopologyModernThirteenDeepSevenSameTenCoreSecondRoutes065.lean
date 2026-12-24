module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1560

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1174⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1174⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1174⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1174⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1174⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1174⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1174]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1174) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1174) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 502) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 182) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 22) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1174 := by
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

end Chunk1560

namespace Chunk1561

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1175⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1175⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1175]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1175) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1175) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 503) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 183) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 23) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1175 := by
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

end Chunk1561

namespace Chunk1562

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 832]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1176⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1176⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1176⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1176⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1176⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1176⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1176]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1176) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1176) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 504) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 184) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 24) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1176 := by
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

end Chunk1562

namespace Chunk1563

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 848], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 864], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 904], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 912], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 928], ⟨#v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]⟩, 1177⟩, #v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1177⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1177]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1177) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1177) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 505) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 185) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 25) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1177 := by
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

end Chunk1563

namespace Chunk1564

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 872], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 880], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 936], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 944], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 1178⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1178⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1178) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 506) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 186) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 26) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1178 := by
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

end Chunk1564

namespace Chunk1565

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1179⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1179⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1179⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1179⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1179⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1179⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1179]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1179) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1179) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 507) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 187) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 27) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1179 := by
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

end Chunk1565

namespace Chunk1566

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1180⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1180⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1180]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1180) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1180) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 508) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 188) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 28) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1180 := by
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

end Chunk1566

namespace Chunk1567

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1181⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 976], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1181⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 992], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1181⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1181⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1181⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1181⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1181]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1181) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1181) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 509) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 189) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 29) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1181 := by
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

end Chunk1567

namespace Chunk1568

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1182⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1000], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1182⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1008], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1182⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1182⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1182]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1182) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1182) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 510) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 190) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 30) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1182 := by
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

end Chunk1568

namespace Chunk1569

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1183⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2104, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1183⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1183]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1183) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1183) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 511) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 191) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 31) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexLeft modelLeaf36Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1183 := by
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

end Chunk1569

namespace Chunk1570

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1184⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1184⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2168, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1184⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2168, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1184⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2168, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1184⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2168, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1184⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1184]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1184) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1184) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 512) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 192) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 32) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 32) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1184 := by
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

end Chunk1570

namespace Chunk1571

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1185⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2296, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1185⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1185]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1185) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1185) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 513) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 193) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 33) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 33) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1185 := by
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

end Chunk1571

namespace Chunk1572

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1186⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1186⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2360, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1186⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1186]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1186) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1186) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 514) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 194) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 34) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 34) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1186 := by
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

end Chunk1572

namespace Chunk1573

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1187⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1187⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2424, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1187⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1187]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1187) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1187) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 515) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 195) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 35) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 35) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1187 := by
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

end Chunk1573

namespace Chunk1574

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2552, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1188⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1188]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1188) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1188) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 516) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 196) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 36) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 36) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1188 := by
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

end Chunk1574

namespace Chunk1575

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1189⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1189⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1189]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1189) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1189) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 517) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 197) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 37) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 37) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1189 := by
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

end Chunk1575

namespace Chunk1576

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1190⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1190⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1190⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1190⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1190⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1190⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1190]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1190) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1190) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 518) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 198) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 38) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 38) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1190 := by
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

end Chunk1576

namespace Chunk1577

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1191⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1191]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1191) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1191) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 519) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 199) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 39) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 39) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1191 := by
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

end Chunk1577

namespace Chunk1578

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 184]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1192⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 216], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1192⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 232], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1192⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 240], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1192⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1192]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1192) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1192) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 520) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 200) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 40) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 40) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1192 := by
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

end Chunk1578

namespace Chunk1579

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1193⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1193⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1193⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 248, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1193⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1193]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1193) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1193) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 521) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 201) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 41) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 41) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1193 := by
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

end Chunk1579

namespace Chunk1580

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1194⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1194⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1194⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1194⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1194⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1194⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 1194⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1194]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1194) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1194) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 522) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 202) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 42) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 42) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1194 := by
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

end Chunk1580

namespace Chunk1581

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 1195⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1195⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1195⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1195⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 264, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 1195⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1195]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1195) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1195) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 523) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 203) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 43) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 43) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1195 := by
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

end Chunk1581

namespace Chunk1582

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 1196⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1196⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1196⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 280, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 1196⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1196]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1196) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1196) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 524) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 204) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 44) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 44) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1196 := by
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

end Chunk1582

namespace Chunk1583

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 120, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]⟩, 1197⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 1197⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1197]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1197) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1197) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 525) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexRight modelSplit31_36Length (i := 205) (by decide)]
  unfold modelSplit36_42
  rw [modelIndexLeft modelSplit36_39Length (i := 45) (by decide)]
  unfold modelSplit36_39
  rw [modelIndexRight modelLeaf36Length (i := 45) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexLeft modelLeaf37Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1197 := by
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

end Chunk1583

#print axioms Chunk1560.target_located
#print axioms Chunk1560.route_verified
#print axioms Chunk1561.target_located
#print axioms Chunk1561.route_verified
#print axioms Chunk1562.target_located
#print axioms Chunk1562.route_verified
#print axioms Chunk1563.target_located
#print axioms Chunk1563.route_verified
#print axioms Chunk1564.target_located
#print axioms Chunk1564.route_verified
#print axioms Chunk1565.target_located
#print axioms Chunk1565.route_verified
#print axioms Chunk1566.target_located
#print axioms Chunk1566.route_verified
#print axioms Chunk1567.target_located
#print axioms Chunk1567.route_verified
#print axioms Chunk1568.target_located
#print axioms Chunk1568.route_verified
#print axioms Chunk1569.target_located
#print axioms Chunk1569.route_verified
#print axioms Chunk1570.target_located
#print axioms Chunk1570.route_verified
#print axioms Chunk1571.target_located
#print axioms Chunk1571.route_verified
#print axioms Chunk1572.target_located
#print axioms Chunk1572.route_verified
#print axioms Chunk1573.target_located
#print axioms Chunk1573.route_verified
#print axioms Chunk1574.target_located
#print axioms Chunk1574.route_verified
#print axioms Chunk1575.target_located
#print axioms Chunk1575.route_verified
#print axioms Chunk1576.target_located
#print axioms Chunk1576.route_verified
#print axioms Chunk1577.target_located
#print axioms Chunk1577.route_verified
#print axioms Chunk1578.target_located
#print axioms Chunk1578.route_verified
#print axioms Chunk1579.target_located
#print axioms Chunk1579.route_verified
#print axioms Chunk1580.target_located
#print axioms Chunk1580.route_verified
#print axioms Chunk1581.target_located
#print axioms Chunk1581.route_verified
#print axioms Chunk1582.target_located
#print axioms Chunk1582.route_verified
#print axioms Chunk1583.target_located
#print axioms Chunk1583.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
