module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1272

def targetRow : Rows := [1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 967⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 967⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 967⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 967⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[967]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 967) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 967) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 295) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 295) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 135) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 71) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 967 := by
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

end Chunk1272

namespace Chunk1273

def targetRow : Rows := [1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 968⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 968⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 968⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[968]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 968) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 968) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 296) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 296) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 136) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 72) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 968 := by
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

end Chunk1273

namespace Chunk1274

def targetRow : Rows := [1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 969⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 969⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 969⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[969]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 969) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 969) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 297) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 297) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 137) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 73) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 969 := by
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

end Chunk1274

namespace Chunk1275

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 970⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 970⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[970]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 970) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 970) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 298) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 298) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 138) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 74) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 970 := by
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

end Chunk1275

namespace Chunk1276

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 971⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 971⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 971⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 971⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 971⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 971⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[971]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 971) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 971) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 299) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 299) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 139) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 75) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 971 := by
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

end Chunk1276

namespace Chunk1277

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 972⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[972]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 972) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 972) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 300) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 300) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 140) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 76) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 972 := by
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

end Chunk1277

namespace Chunk1278

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]⟩, 972⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 972⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[972]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 972) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 972) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 300) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 300) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 140) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 76) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 972 := by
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

end Chunk1278

namespace Chunk1279

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 972⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 520], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 4, 9, 3, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 9, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 5, 9, 3, 4, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 9, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 6, 9, 3, 4, 5, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 9, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 7, 9, 3, 4, 5, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]⟩, 972⟩, #v[1, 0, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 972⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[972]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 972) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 972) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 300) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 300) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 140) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 76) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 972 := by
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

end Chunk1279

namespace Chunk1280

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[973]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 973) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 973) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 301) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 301) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 141) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 77) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 973 := by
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

end Chunk1280

namespace Chunk1281

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 973⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 7, 9, 3, 5, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 7, 9, 3, 4, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 9, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 6, 7, 9, 3, 4, 5, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 6, 3, 7, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 4, 8, 9, 3, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[973]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 973) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 973) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 301) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 301) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 141) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 77) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 973 := by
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

end Chunk1281

namespace Chunk1282

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 6, 7, 3, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 5, 8, 9, 3, 4, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 6, 7, 8, 3, 9, 4, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 6, 8, 9, 3, 4, 5, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]⟩, 973⟩, #v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 973⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[973]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 973) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 973) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 301) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 301) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 141) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 77) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 973 := by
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

end Chunk1282

namespace Chunk1283

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 973⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 536], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 552], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 5, 9, 3, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 584], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 6, 9, 3, 5, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 6, 9, 3, 4, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 648], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 7, 9, 3, 5, 6, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[973]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 973) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 973) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 301) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 301) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 141) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 77) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 973 := by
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

end Chunk1283

namespace Chunk1284

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 7, 9, 3, 4, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 9, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 6, 7, 9, 3, 4, 5, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 776], ⟨#v[1, 0, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 6, 3, 7, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 4, 8, 9, 3, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 6, 7, 3, 8, 9, 4, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 5, 8, 9, 3, 4, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 6, 7, 8, 3, 9, 4, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 6, 8, 9, 3, 4, 5, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]⟩, 973⟩, #v[1, 0, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 973⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[973]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 973) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 973) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 301) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 301) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 141) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 77) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 973 := by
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

end Chunk1284

namespace Chunk1285

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[974]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 974) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 974) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 302) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 302) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 142) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 78) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 974 := by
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

end Chunk1285

namespace Chunk1286

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 616], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 6, 9, 3, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 680], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 7, 9, 3, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 712], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 6, 7, 9, 3, 5, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 5, 6, 7, 9, 3, 4, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 7, 3, 4, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 5, 8, 9, 3, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 7, 3, 8, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 6, 8, 9, 3, 5, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 7, 8, 3, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 5, 6, 8, 9, 3, 4, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[974]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 974) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 974) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 302) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 302) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 142) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 78) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 974 := by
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

end Chunk1286

namespace Chunk1287

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 7, 3, 8, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 4, 7, 8, 9, 3, 5, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 7, 8, 3, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 5, 7, 8, 9, 3, 4, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]⟩, 974⟩, #v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 974⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 360], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 424], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[974]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 974) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 974) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 302) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 302) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 142) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 78) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 974 := by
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

end Chunk1287

namespace Chunk1288

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 456], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 974⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 568], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 600], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 616], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 6, 9, 3, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 664], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 680], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 7, 9, 3, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 712], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 6, 7, 9, 3, 5, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 9, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 5, 6, 7, 9, 3, 4, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[1, 0, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 7, 3, 4, 8, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 5, 8, 9, 3, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[974]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 974) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 974) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 302) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 302) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 142) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 78) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 974 := by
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

end Chunk1288

namespace Chunk1289

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[1, 0, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 7, 3, 8, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 6, 8, 9, 3, 5, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 7, 8, 3, 4, 9, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 5, 6, 8, 9, 3, 4, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[1, 0, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 7, 3, 8, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 4, 7, 8, 9, 3, 5, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 7, 8, 3, 9, 4, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 5, 7, 8, 9, 3, 4, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]⟩, 974⟩, #v[1, 0, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 974⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[974]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 974) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 974) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 302) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 302) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 142) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 78) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 974 := by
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

end Chunk1289

namespace Chunk1290

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 744], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 4, 5, 6, 7, 9, 3, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 872], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 8, 3, 4, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 4, 5, 6, 8, 9, 3, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[975]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 975) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 975) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 303) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 303) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 143) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 79) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 975 := by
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

end Chunk1290

namespace Chunk1291

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 936], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 8, 3, 4, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 4, 5, 7, 8, 9, 3, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 968], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 8, 3, 9, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 4, 6, 7, 8, 9, 3, 5, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 975⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 440], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 472], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 488], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 975⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 696], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 728], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 744], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[975]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 975) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 975) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 303) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 303) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 143) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 79) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 975 := by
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

end Chunk1291

namespace Chunk1292

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 9, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 4, 5, 6, 7, 9, 3, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 824], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 856], ⟨#v[1, 0, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 872], ⟨#v[1, 0, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 8, 3, 4, 5, 9, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 4, 5, 6, 8, 9, 3, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 920], ⟨#v[1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 936], ⟨#v[1, 0, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 8, 3, 4, 9, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 4, 5, 7, 8, 9, 3, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 968], ⟨#v[1, 0, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 8, 3, 9, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 4, 6, 7, 8, 9, 3, 5, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]⟩, 975⟩, #v[1, 0, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 975⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[975]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 975) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 975) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 303) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 303) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 143) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 79) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 975 := by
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

end Chunk1292

namespace Chunk1293

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 976⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 952], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 984], ⟨#v[1, 0, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 1000], ⟨#v[1, 0, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]⟩, 976⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 976⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[976]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 976) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 976) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 304) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 304) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 144) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 80) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 976 := by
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

end Chunk1293

namespace Chunk1294

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 977⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 977⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[977]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 977) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 977) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 305) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 305) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 145) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 81) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 977 := by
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

end Chunk1294

namespace Chunk1295

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 978⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 978⟩, #v[1, 0, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[978]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 978) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 978) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 306) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 306) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 146) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 82) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexRight modelLeaf29Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 978 := by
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

end Chunk1295

#print axioms Chunk1272.target_located
#print axioms Chunk1272.route_verified
#print axioms Chunk1273.target_located
#print axioms Chunk1273.route_verified
#print axioms Chunk1274.target_located
#print axioms Chunk1274.route_verified
#print axioms Chunk1275.target_located
#print axioms Chunk1275.route_verified
#print axioms Chunk1276.target_located
#print axioms Chunk1276.route_verified
#print axioms Chunk1277.target_located
#print axioms Chunk1277.route_verified
#print axioms Chunk1278.target_located
#print axioms Chunk1278.route_verified
#print axioms Chunk1279.target_located
#print axioms Chunk1279.route_verified
#print axioms Chunk1280.target_located
#print axioms Chunk1280.route_verified
#print axioms Chunk1281.target_located
#print axioms Chunk1281.route_verified
#print axioms Chunk1282.target_located
#print axioms Chunk1282.route_verified
#print axioms Chunk1283.target_located
#print axioms Chunk1283.route_verified
#print axioms Chunk1284.target_located
#print axioms Chunk1284.route_verified
#print axioms Chunk1285.target_located
#print axioms Chunk1285.route_verified
#print axioms Chunk1286.target_located
#print axioms Chunk1286.route_verified
#print axioms Chunk1287.target_located
#print axioms Chunk1287.route_verified
#print axioms Chunk1288.target_located
#print axioms Chunk1288.route_verified
#print axioms Chunk1289.target_located
#print axioms Chunk1289.route_verified
#print axioms Chunk1290.target_located
#print axioms Chunk1290.route_verified
#print axioms Chunk1291.target_located
#print axioms Chunk1291.route_verified
#print axioms Chunk1292.target_located
#print axioms Chunk1292.route_verified
#print axioms Chunk1293.target_located
#print axioms Chunk1293.route_verified
#print axioms Chunk1294.target_located
#print axioms Chunk1294.route_verified
#print axioms Chunk1295.target_located
#print axioms Chunk1295.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
