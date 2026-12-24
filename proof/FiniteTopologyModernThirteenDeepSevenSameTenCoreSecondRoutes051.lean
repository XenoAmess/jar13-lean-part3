module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1224

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 941⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[0, 1, 11, 4, 3, 5, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 4, 3, 5, 6, 7, 8, 9, 11, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[0, 1, 11, 4, 5, 3, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 5, 3, 4, 6, 7, 8, 9, 11, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[0, 1, 11, 4, 5, 6, 3, 7, 8, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 6, 3, 4, 5, 7, 8, 9, 11, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[0, 1, 11, 4, 5, 6, 7, 3, 8, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 7, 3, 4, 5, 6, 8, 9, 11, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[0, 1, 11, 4, 5, 6, 7, 8, 3, 9, 2, 10]⟩, 941⟩, #v[0, 1, 10, 8, 3, 4, 5, 6, 7, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[1, 0, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[1, 0, 11, 4, 3, 5, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 4, 3, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[1, 0, 11, 4, 5, 3, 6, 7, 8, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 5, 3, 4, 6, 7, 8, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[1, 0, 11, 4, 5, 6, 3, 7, 8, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 6, 3, 4, 5, 7, 8, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[1, 0, 11, 4, 5, 6, 7, 3, 8, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 7, 3, 4, 5, 6, 8, 9, 11, 2]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[1, 0, 11, 4, 5, 6, 7, 8, 3, 9, 2, 10]⟩, 941⟩, #v[1, 0, 10, 8, 3, 4, 5, 6, 7, 9, 11, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[941]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 941) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 941) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 269) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 269) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 109) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 45) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 941 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk1224

namespace Chunk1225

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 942⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 942⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 942⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[942]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 942) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 942) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 270) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 270) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 110) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 46) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 942 := by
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

end Chunk1225

namespace Chunk1226

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 943⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 943⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 943⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 943⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1288], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 943⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 943⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 943⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 943⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 943⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[943]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 943) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 943) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 271) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 271) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 111) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 47) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 943 := by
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

end Chunk1226

namespace Chunk1227

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1304], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1320], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1352], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1416], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 944⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 944⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[944]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 944) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 944) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 272) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 272) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 112) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 48) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 944 := by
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

end Chunk1227

namespace Chunk1228

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1368], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1384], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1432], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1448], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1480], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 945⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 945⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[945]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 945) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 945) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 273) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 273) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 113) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 49) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 945 := by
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

end Chunk1228

namespace Chunk1229

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 945⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 945⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[945]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 945) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 945) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 273) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 273) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 113) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 49) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 945 := by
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

end Chunk1229

namespace Chunk1230

def targetRow : Rows := [1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 946⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 946⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 946⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1496], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 946⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1512], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 946⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 946⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 946⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 946⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 946⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 946⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[946]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 946) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 946) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 274) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 274) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 114) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 50) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 946 := by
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

end Chunk1230

namespace Chunk1231

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 947⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 947⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 947⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 947⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 947⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 947⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[947]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 947) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 947) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 275) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 275) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 115) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 51) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 947 := by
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

end Chunk1231

namespace Chunk1232

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 948⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 948⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 948⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 948⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[948]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 948) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 948) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 276) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 276) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 116) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 52) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 948 := by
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

end Chunk1232

namespace Chunk1233

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 949⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 949⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 949⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 949⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 949⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 949⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 949⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[949]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 949) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 949) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 277) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 277) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 117) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 53) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 949 := by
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

end Chunk1233

namespace Chunk1234

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 949⟩, #v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 949⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 949⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 949⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 949⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 949⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 949⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[949]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 949) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 949) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 277) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 277) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 117) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 53) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 949 := by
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

end Chunk1234

namespace Chunk1235

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 950⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 950⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 950⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 950⟩, #v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 950⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 950⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[950]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 950) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 950) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 278) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 278) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 118) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 54) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 950 := by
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

end Chunk1235

namespace Chunk1236

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 951⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 951⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[951]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 951) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 951) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 279) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 279) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 119) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 55) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 951 := by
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

end Chunk1236

namespace Chunk1237

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 951⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 951⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 951⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 951⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 5, 9, 4, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[951]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 951) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 951) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 279) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 279) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 119) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 55) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 951 := by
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

end Chunk1237

namespace Chunk1238

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 951⟩, #v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 951⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 951⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 951⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 951⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 951⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[951]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 951) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 951) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 279) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 279) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 119) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 55) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 951 := by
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

end Chunk1238

namespace Chunk1239

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 952⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[952]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 952) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 952) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 280) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 280) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 120) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 56) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 952 := by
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

end Chunk1239

namespace Chunk1240

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 7, 9, 4, 5, 6, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[952]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 952) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 952) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 280) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 280) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 120) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 56) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 952 := by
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

end Chunk1240

namespace Chunk1241

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 952⟩, #v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 952⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[952]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 952) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 952) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 280) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 280) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 120) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 56) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 952 := by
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

end Chunk1241

namespace Chunk1242

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[953]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 953) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 953) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 281) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 281) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 121) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 57) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 953 := by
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

end Chunk1242

namespace Chunk1243

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 953⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 953⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 953⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 953⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 953⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[953]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 953) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 953) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 281) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 281) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 121) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 57) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 953 := by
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

end Chunk1243

namespace Chunk1244

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 2, 1, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 2, 1, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 953⟩, #v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 953⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 953⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 953⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 953⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[953]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 953) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 953) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 281) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 281) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 121) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 57) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 953 := by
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

end Chunk1244

namespace Chunk1245

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[954]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 954) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 954) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 282) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 282) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 122) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 58) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 954 := by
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

end Chunk1245

namespace Chunk1246

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 954⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 954⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[954]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 954) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 954) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 282) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 282) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 122) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 58) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 954 := by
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

end Chunk1246

namespace Chunk1247

def targetRow : Rows := [1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 2, 1, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 2, 1, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 954⟩, #v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 954⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 954⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[954]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 954) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 954) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 282) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 282) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexRight modelSplit26_28Length (i := 122) (by decide)]
  unfold modelSplit28_31
  rw [modelIndexRight modelLeaf28Length (i := 58) (by decide)]
  unfold modelSplit29_31
  rw [modelIndexLeft modelLeaf29Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 954 := by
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

end Chunk1247

#print axioms Chunk1224.target_located
#print axioms Chunk1224.route_verified
#print axioms Chunk1225.target_located
#print axioms Chunk1225.route_verified
#print axioms Chunk1226.target_located
#print axioms Chunk1226.route_verified
#print axioms Chunk1227.target_located
#print axioms Chunk1227.route_verified
#print axioms Chunk1228.target_located
#print axioms Chunk1228.route_verified
#print axioms Chunk1229.target_located
#print axioms Chunk1229.route_verified
#print axioms Chunk1230.target_located
#print axioms Chunk1230.route_verified
#print axioms Chunk1231.target_located
#print axioms Chunk1231.route_verified
#print axioms Chunk1232.target_located
#print axioms Chunk1232.route_verified
#print axioms Chunk1233.target_located
#print axioms Chunk1233.route_verified
#print axioms Chunk1234.target_located
#print axioms Chunk1234.route_verified
#print axioms Chunk1235.target_located
#print axioms Chunk1235.route_verified
#print axioms Chunk1236.target_located
#print axioms Chunk1236.route_verified
#print axioms Chunk1237.target_located
#print axioms Chunk1237.route_verified
#print axioms Chunk1238.target_located
#print axioms Chunk1238.route_verified
#print axioms Chunk1239.target_located
#print axioms Chunk1239.route_verified
#print axioms Chunk1240.target_located
#print axioms Chunk1240.route_verified
#print axioms Chunk1241.target_located
#print axioms Chunk1241.route_verified
#print axioms Chunk1242.target_located
#print axioms Chunk1242.route_verified
#print axioms Chunk1243.target_located
#print axioms Chunk1243.route_verified
#print axioms Chunk1244.target_located
#print axioms Chunk1244.route_verified
#print axioms Chunk1245.target_located
#print axioms Chunk1245.route_verified
#print axioms Chunk1246.target_located
#print axioms Chunk1246.route_verified
#print axioms Chunk1247.target_located
#print axioms Chunk1247.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
