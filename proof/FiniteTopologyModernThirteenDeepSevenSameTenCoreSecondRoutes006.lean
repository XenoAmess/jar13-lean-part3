module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0144

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 133⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 133⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 133⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 133⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 133⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 133⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[133]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 133) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 133) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 133) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 133) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 133) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 69) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 133 := by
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

end Chunk0144

namespace Chunk0145

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 134⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 134⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[134]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 134) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 134) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 134) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 134) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 134) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 70) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 134 := by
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

end Chunk0145

namespace Chunk0146

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 135⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 135⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 135⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 135⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[135]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 135) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 135) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 135) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 135) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 135) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 71) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 135 := by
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

end Chunk0146

namespace Chunk0147

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[136]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 136) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 136) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 136) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 136) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 136) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 72) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 136 := by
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

end Chunk0147

namespace Chunk0148

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1532], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 137⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1528], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 137⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[137]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 137) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 137) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 137) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 137) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 137) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 73) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 137 := by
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

end Chunk0148

namespace Chunk0149

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 138⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 138⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 138⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 138⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 138⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 138⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 138⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[138]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 138) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 138) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 138) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 138) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 138) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 74) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 138 := by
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

end Chunk0149

namespace Chunk0150

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 139⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 139⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 139⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 139⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 139⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[139]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 139) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 139) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 139) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 139) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 139) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 75) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 139 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0150

namespace Chunk0151

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 140⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 140⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[140]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 140) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 140) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 140) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 140) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 140) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 76) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 140 := by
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

end Chunk0151

namespace Chunk0152

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 141⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[141]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 141) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 141) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 141) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 141) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 141) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 77) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 141 := by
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

end Chunk0152

namespace Chunk0153

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 141⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 141⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 141⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[141]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 141) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 141) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 141) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 141) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 141) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 77) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 141 := by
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

end Chunk0153

namespace Chunk0154

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 142⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[142]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 142) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 142) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 142) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 142) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 142) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 78) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 142 := by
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

end Chunk0154

namespace Chunk0155

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1532], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 143⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 143⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[143]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 143) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 143) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 143) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 143) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 143) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 79) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 143 := by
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

end Chunk0155

namespace Chunk0156

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 1528], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 143⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[143]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 143) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 143) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 143) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 143) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 143) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 79) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 143 := by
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

end Chunk0156

namespace Chunk0157

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 144⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 144⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 144⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 144⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[144]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 144) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 144) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 144) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 144) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 144) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 80) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 144 := by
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

end Chunk0157

namespace Chunk0158

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 145⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 145⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 145⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 145⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[145]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 145) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 145) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 145) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 145) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 145) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 81) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 145 := by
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

end Chunk0158

namespace Chunk0159

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 146⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[146]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 146) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 146) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 146) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 146) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 146) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 82) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 146 := by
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

end Chunk0159

namespace Chunk0160

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 146⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[146]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 146) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 146) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 146) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 146) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 146) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 82) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 146 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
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

end Chunk0160

namespace Chunk0161

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 147⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 147⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[147]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 147) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 147) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 147) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 147) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 147) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 83) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 147 := by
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

end Chunk0161

namespace Chunk0162

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 147⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 147⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 147⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[147]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 147) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 147) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 147) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 147) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 147) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 83) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 147 := by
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

end Chunk0162

namespace Chunk0163

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 148⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[148]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 148) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 148) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 148) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 148) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 148) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 84) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 148 := by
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

end Chunk0163

namespace Chunk0164

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1532], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[149]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 149) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 149) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 149) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 149) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 149) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 85) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 149 := by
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

end Chunk0164

namespace Chunk0165

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 149⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 1528], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 149⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[149]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 149) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 149) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 149) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 149) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 149) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 85) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 149 := by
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

end Chunk0165

namespace Chunk0166

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 150⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 150⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 150⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 150⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 150⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[150]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 150) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 150) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 150) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 150) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 150) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 86) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 150 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0166

namespace Chunk0167

def targetRow : Rows := [1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 151⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 151⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 151⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 151⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 151⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 151⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 151⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[151]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 151) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 151) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 151) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 151) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 151) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 87) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexRight modelLeaf03Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 151 := by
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

end Chunk0167

#print axioms Chunk0144.target_located
#print axioms Chunk0144.route_verified
#print axioms Chunk0145.target_located
#print axioms Chunk0145.route_verified
#print axioms Chunk0146.target_located
#print axioms Chunk0146.route_verified
#print axioms Chunk0147.target_located
#print axioms Chunk0147.route_verified
#print axioms Chunk0148.target_located
#print axioms Chunk0148.route_verified
#print axioms Chunk0149.target_located
#print axioms Chunk0149.route_verified
#print axioms Chunk0150.target_located
#print axioms Chunk0150.route_verified
#print axioms Chunk0151.target_located
#print axioms Chunk0151.route_verified
#print axioms Chunk0152.target_located
#print axioms Chunk0152.route_verified
#print axioms Chunk0153.target_located
#print axioms Chunk0153.route_verified
#print axioms Chunk0154.target_located
#print axioms Chunk0154.route_verified
#print axioms Chunk0155.target_located
#print axioms Chunk0155.route_verified
#print axioms Chunk0156.target_located
#print axioms Chunk0156.route_verified
#print axioms Chunk0157.target_located
#print axioms Chunk0157.route_verified
#print axioms Chunk0158.target_located
#print axioms Chunk0158.route_verified
#print axioms Chunk0159.target_located
#print axioms Chunk0159.route_verified
#print axioms Chunk0160.target_located
#print axioms Chunk0160.route_verified
#print axioms Chunk0161.target_located
#print axioms Chunk0161.route_verified
#print axioms Chunk0162.target_located
#print axioms Chunk0162.route_verified
#print axioms Chunk0163.target_located
#print axioms Chunk0163.route_verified
#print axioms Chunk0164.target_located
#print axioms Chunk0164.route_verified
#print axioms Chunk0165.target_located
#print axioms Chunk0165.route_verified
#print axioms Chunk0166.target_located
#print axioms Chunk0166.route_verified
#print axioms Chunk0167.target_located
#print axioms Chunk0167.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
