module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0408

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 328⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 328⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 328⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 328⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[328]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 328) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 328) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 328) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 8) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 8) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 328 := by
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

end Chunk0408

namespace Chunk0409

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 329⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 329⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[329]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 329) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 329) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 329) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 9) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 9) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 329 := by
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

end Chunk0409

namespace Chunk0410

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 330⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[330]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 330) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 330) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 330) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 10) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 10) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 330 := by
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

end Chunk0410

namespace Chunk0411

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 331⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 331⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[331]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 331) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 331) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 331) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 11) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 11) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 331 := by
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

end Chunk0411

namespace Chunk0412

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 332⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 332⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[332]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 332) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 332) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 332) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 12) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 12) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 332 := by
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

end Chunk0412

namespace Chunk0413

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1288], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1544], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 333⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 333⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[333]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 333) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 333) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 333) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 13) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 13) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 333 := by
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

end Chunk0413

namespace Chunk0414

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1304], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1320], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1352], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1416], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1560], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1576], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1608], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1672], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1800], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 334⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[334]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 334) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 334) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 334) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 14) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 14) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 334 := by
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

end Chunk0414

namespace Chunk0415

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 334⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 334⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[334]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 334) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 334) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 334) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 14) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 14) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 334 := by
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

end Chunk0415

namespace Chunk0416

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1368], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1384], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1432], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1448], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1480], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1624], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1640], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1688], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1704], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1736], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[335]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 335) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 335) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 335) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 15) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 15) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 335 := by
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

end Chunk0416

namespace Chunk0417

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1816], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1832], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1864], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1928], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 335⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 335⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 335⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[335]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 335) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 335) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 335) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 15) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 15) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 335 := by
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

end Chunk0417

namespace Chunk0418

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1496], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1512], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1752], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1768], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1880], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1896], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1944], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1960], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1992], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[336]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 336) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 336) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 336) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 16) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 16) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 336 := by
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

end Chunk0418

namespace Chunk0419

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 336⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 336⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 336⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 336⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[336]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 336) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 336) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 336) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 16) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 16) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 336 := by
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

end Chunk0419

namespace Chunk0420

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 2008], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 2024], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 337⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[337]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 337) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 337) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 337) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 17) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 17) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 337 := by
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

end Chunk0420

namespace Chunk0421

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 338⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[338]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 338) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 338) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 338) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 18) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 18) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 338 := by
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

end Chunk0421

namespace Chunk0422

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 40]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 40], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 48], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 72], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 80], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 136], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 144], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 264], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 272], ⟨#v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 520], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 528], ⟨#v[0, 1, 2, 4, 3, 6, 7, 8, 9, 5, 10, 11]⟩, 339⟩, #v[0, 1, 2, 4, 3, 9, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[339]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 339) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 339) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 339) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 19) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 19) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 339 := by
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

end Chunk0422

namespace Chunk0423

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 340⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 340⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 340⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[340]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 340) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 340) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 340) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 20) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 20) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 340 := by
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

end Chunk0423

namespace Chunk0424

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 288], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 320], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 384], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 544], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 576], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 640], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 768], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[341]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 341) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 341) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 341) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 21) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 21) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 341 := by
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

end Chunk0424

namespace Chunk0425

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 112], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 168], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 176], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 200], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 208], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 296], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 304], ⟨#v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 328], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 336], ⟨#v[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 392], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 400], ⟨#v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 552], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 560], ⟨#v[0, 1, 2, 4, 3, 5, 7, 8, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 584], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 592], ⟨#v[0, 1, 2, 4, 3, 7, 5, 8, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 6, 9, 5, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[342]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 342) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 342) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 342) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 22) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 22) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 342 := by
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

end Chunk0425

namespace Chunk0426

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 648], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 656], ⟨#v[0, 1, 2, 4, 3, 7, 8, 5, 9, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 776], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 784], ⟨#v[0, 1, 2, 4, 3, 7, 8, 9, 5, 6, 10, 11]⟩, 342⟩, #v[0, 1, 2, 4, 3, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 342⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 342⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 342⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 342⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[342]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 342) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 342) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 342) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 22) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 22) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 342 := by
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

end Chunk0426

namespace Chunk0427

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 343⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[343]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 343) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 343) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 343) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 23) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 23) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 343 := by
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

end Chunk0427

namespace Chunk0428

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 672], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 704], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 800], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 832], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 896], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 344⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 344⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 344⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 344⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 344⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 344⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[344]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 344) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 344) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 344) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 24) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 24) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 344 := by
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

end Chunk0428

namespace Chunk0429

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 240], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 368], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 424], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 432], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 456], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 464], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 624], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 680], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 688], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 712], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 720], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 9, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[345]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 345) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 345) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 345) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 25) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 25) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 345 := by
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

end Chunk0429

namespace Chunk0430

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[0, 1, 2, 4, 3, 8, 5, 9, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[0, 1, 2, 4, 3, 8, 9, 5, 6, 7, 10, 11]⟩, 345⟩, #v[0, 1, 2, 4, 3, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 345⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 345⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 345⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 345⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 345⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[345]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 345) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 345) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 345) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 25) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 25) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 345 := by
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

end Chunk0430

namespace Chunk0431

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[346]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 346) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 346) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 346) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 26) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 26) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 346 := by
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

end Chunk0431

#print axioms Chunk0408.target_located
#print axioms Chunk0408.route_verified
#print axioms Chunk0409.target_located
#print axioms Chunk0409.route_verified
#print axioms Chunk0410.target_located
#print axioms Chunk0410.route_verified
#print axioms Chunk0411.target_located
#print axioms Chunk0411.route_verified
#print axioms Chunk0412.target_located
#print axioms Chunk0412.route_verified
#print axioms Chunk0413.target_located
#print axioms Chunk0413.route_verified
#print axioms Chunk0414.target_located
#print axioms Chunk0414.route_verified
#print axioms Chunk0415.target_located
#print axioms Chunk0415.route_verified
#print axioms Chunk0416.target_located
#print axioms Chunk0416.route_verified
#print axioms Chunk0417.target_located
#print axioms Chunk0417.route_verified
#print axioms Chunk0418.target_located
#print axioms Chunk0418.route_verified
#print axioms Chunk0419.target_located
#print axioms Chunk0419.route_verified
#print axioms Chunk0420.target_located
#print axioms Chunk0420.route_verified
#print axioms Chunk0421.target_located
#print axioms Chunk0421.route_verified
#print axioms Chunk0422.target_located
#print axioms Chunk0422.route_verified
#print axioms Chunk0423.target_located
#print axioms Chunk0423.route_verified
#print axioms Chunk0424.target_located
#print axioms Chunk0424.route_verified
#print axioms Chunk0425.target_located
#print axioms Chunk0425.route_verified
#print axioms Chunk0426.target_located
#print axioms Chunk0426.route_verified
#print axioms Chunk0427.target_located
#print axioms Chunk0427.route_verified
#print axioms Chunk0428.target_located
#print axioms Chunk0428.route_verified
#print axioms Chunk0429.target_located
#print axioms Chunk0429.route_verified
#print axioms Chunk0430.target_located
#print axioms Chunk0430.route_verified
#print axioms Chunk0431.target_located
#print axioms Chunk0431.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
