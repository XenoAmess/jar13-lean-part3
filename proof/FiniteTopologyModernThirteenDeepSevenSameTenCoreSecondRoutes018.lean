module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0432

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 346⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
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

end Chunk0432

namespace Chunk0433

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 347⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 347⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 347⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[347]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 347) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 347) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 347) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 27) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 27) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 347 := by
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

end Chunk0433

namespace Chunk0434

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 488]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 496], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 348⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 752], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 9, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 936], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 944], ⟨#v[0, 1, 2, 4, 3, 5, 9, 6, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 968], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 976], ⟨#v[0, 1, 2, 4, 3, 9, 5, 6, 7, 8, 10, 11]⟩, 348⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 348⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 348⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 348⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 348⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 348⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 348⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[348]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 348) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 348) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 348) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 28) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 28) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 348 := by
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

end Chunk0434

namespace Chunk0435

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 488]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 348⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 348⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 348⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 348⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[348]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 348) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 348) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 348) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 28) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 28) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 348 := by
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

end Chunk0435

namespace Chunk0436

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[349]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 349) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 349) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 349) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 29) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 29) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 349 := by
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

end Chunk0436

namespace Chunk0437

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 349⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[349]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 349) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 349) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 349) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 29) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 29) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 349 := by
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

end Chunk0437

namespace Chunk0438

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 350⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 350⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[350]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 350) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 350) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 350) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 30) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 30) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 350 := by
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

end Chunk0438

namespace Chunk0439

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 351⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[351]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 351) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 351) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 351) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 31) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 31) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 351 := by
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

end Chunk0439

namespace Chunk0440

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 352⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2072, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 352⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[352]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 352) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 352) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 352) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 32) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 32) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 352 := by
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

end Chunk0440

namespace Chunk0441

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1304], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1560], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 353⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 353⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 353⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[353]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 353) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 353) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 353) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 33) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 33) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 353 := by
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

end Chunk0441

namespace Chunk0442

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1368], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1432], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1624], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1688], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1816], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 354⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[354]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 354) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 354) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 354) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 34) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 34) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 354 := by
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

end Chunk0442

namespace Chunk0443

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1496], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1752], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1880], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1944], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[355]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 355) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 355) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 355) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 35) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 35) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 355 := by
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

end Chunk0443

namespace Chunk0444

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 355⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[355]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 355) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 355) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 355) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 35) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 35) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 355 := by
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

end Chunk0444

namespace Chunk0445

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 2008], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[356]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 356) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 356) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 356) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 36) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 36) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 356 := by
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

end Chunk0445

namespace Chunk0446

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 356⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[356]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 356) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 356) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 356) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 36) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 36) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 356 := by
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

end Chunk0446

namespace Chunk0447

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 357⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[357]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 357) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 357) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 357) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 37) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 37) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 357 := by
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

end Chunk0447

namespace Chunk0448

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 88]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 88], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 104], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 112], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 152], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 168], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 176], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 280], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 296], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 304], ⟨#v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 536], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 552], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 9, 6, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 5, 4, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 560], ⟨#v[0, 1, 2, 5, 3, 4, 7, 8, 9, 6, 10, 11]⟩, 358⟩, #v[0, 1, 2, 4, 5, 3, 9, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[358]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 358) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 358) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 358) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 38) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 38) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 358 := by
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

end Chunk0448

namespace Chunk0449

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 359⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 359⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 359⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[359]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 359) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 359) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 359) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 39) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 39) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 359 := by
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

end Chunk0449

namespace Chunk0450

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 200]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 208], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 224], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 336], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 352], ⟨#v[0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 392], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 400], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 416], ⟨#v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 592], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 608], ⟨#v[0, 1, 2, 4, 5, 3, 6, 8, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 648], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 656], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 672], ⟨#v[0, 1, 2, 4, 5, 3, 8, 6, 9, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 776], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[360]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 360) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 360) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 360) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 40) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 40) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 360 := by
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

end Chunk0450

namespace Chunk0451

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 200]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 784], ⟨#v[0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 800], ⟨#v[0, 1, 2, 4, 5, 3, 8, 9, 6, 7, 10, 11]⟩, 360⟩, #v[0, 1, 2, 5, 3, 4, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[360]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 360) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 360) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 360) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 40) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 40) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 360 := by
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

end Chunk0451

namespace Chunk0452

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 216]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 232], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 240], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 360], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 368], ⟨#v[0, 1, 2, 5, 3, 4, 6, 8, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 408], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 424], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 432], ⟨#v[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 616], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 624], ⟨#v[0, 1, 2, 5, 3, 4, 6, 8, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 664], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 680], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 688], ⟨#v[0, 1, 2, 5, 3, 4, 8, 6, 9, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[361]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 361) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 361) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 361) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 41) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 41) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 361 := by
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

end Chunk0452

namespace Chunk0453

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 216]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[0, 1, 2, 3, 5, 4, 8, 9, 6, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 3, 5, 4, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[0, 1, 2, 5, 3, 4, 8, 9, 6, 7, 10, 11]⟩, 361⟩, #v[0, 1, 2, 4, 5, 3, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 361⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[361]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 361) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 361) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 361) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 41) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 41) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 361 := by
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

end Chunk0453

namespace Chunk0454

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 216]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 560], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 592], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 608], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 361⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[361]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 361) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 361) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 361) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 41) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 41) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 361 := by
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

end Chunk0454

namespace Chunk0455

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 362⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[362]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 362) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 362) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 362) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 42) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 42) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexRight modelLeaf10Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 362 := by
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

end Chunk0455

#print axioms Chunk0432.target_located
#print axioms Chunk0432.route_verified
#print axioms Chunk0433.target_located
#print axioms Chunk0433.route_verified
#print axioms Chunk0434.target_located
#print axioms Chunk0434.route_verified
#print axioms Chunk0435.target_located
#print axioms Chunk0435.route_verified
#print axioms Chunk0436.target_located
#print axioms Chunk0436.route_verified
#print axioms Chunk0437.target_located
#print axioms Chunk0437.route_verified
#print axioms Chunk0438.target_located
#print axioms Chunk0438.route_verified
#print axioms Chunk0439.target_located
#print axioms Chunk0439.route_verified
#print axioms Chunk0440.target_located
#print axioms Chunk0440.route_verified
#print axioms Chunk0441.target_located
#print axioms Chunk0441.route_verified
#print axioms Chunk0442.target_located
#print axioms Chunk0442.route_verified
#print axioms Chunk0443.target_located
#print axioms Chunk0443.route_verified
#print axioms Chunk0444.target_located
#print axioms Chunk0444.route_verified
#print axioms Chunk0445.target_located
#print axioms Chunk0445.route_verified
#print axioms Chunk0446.target_located
#print axioms Chunk0446.route_verified
#print axioms Chunk0447.target_located
#print axioms Chunk0447.route_verified
#print axioms Chunk0448.target_located
#print axioms Chunk0448.route_verified
#print axioms Chunk0449.target_located
#print axioms Chunk0449.route_verified
#print axioms Chunk0450.target_located
#print axioms Chunk0450.route_verified
#print axioms Chunk0451.target_located
#print axioms Chunk0451.route_verified
#print axioms Chunk0452.target_located
#print axioms Chunk0452.route_verified
#print axioms Chunk0453.target_located
#print axioms Chunk0453.route_verified
#print axioms Chunk0454.target_located
#print axioms Chunk0454.route_verified
#print axioms Chunk0455.target_located
#print axioms Chunk0455.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
