module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0000

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 0⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[0]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 0) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 0) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 0) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 0) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 0) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 0 := by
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

end Chunk0000

namespace Chunk0001

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 1) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 1) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 1) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 1) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1 := by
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

end Chunk0001

namespace Chunk0002

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 2⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 2) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 2) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 2) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 2) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 2) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2 := by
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

end Chunk0002

namespace Chunk0003

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 3⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 3⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 3⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 3⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 3⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 3⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 3) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 3) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 3) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 3) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 3) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3 := by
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

end Chunk0003

namespace Chunk0004

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 4⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 4⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 4⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 4⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 4⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 4⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 4⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 4⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 4⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[4]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 4) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 4) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 4) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 4) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 4) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 4 := by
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

end Chunk0004

namespace Chunk0005

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 5⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 5⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[5]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 5) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 5) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 5) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 5) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 5) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 5 := by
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

end Chunk0005

namespace Chunk0006

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 6⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[6]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 6) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 6) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 6) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 6) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 6) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 6 := by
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

end Chunk0006

namespace Chunk0007

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 7⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[7]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 7) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 7) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 7) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 7) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 7) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 7 := by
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

end Chunk0007

namespace Chunk0008

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 8⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 8⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 8⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 8⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 8⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 8⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[8]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 8) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 8) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 8) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 8) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 8) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 8 := by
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

end Chunk0008

namespace Chunk0009

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1276]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 1276], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 9⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 9⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 9⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[9]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 9) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 9) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 9) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 9) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 9) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 9 := by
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

end Chunk0009

namespace Chunk0010

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 10⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[10]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 10) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 10) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 10) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 10) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 10) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 10 := by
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

end Chunk0010

namespace Chunk0011

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 11⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[11]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 11) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 11) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 11) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 11) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 11) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 11 := by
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

end Chunk0011

namespace Chunk0012

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 12⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 12⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 12⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 12⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 12⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 12⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[12]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 12) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 12) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 12) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 12) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 12) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 12 := by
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

end Chunk0012

namespace Chunk0013

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2304, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[13]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 13) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 13) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 13) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 13) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 13) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 13 := by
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

end Chunk0013

namespace Chunk0014

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 14⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[14]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 14) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 14) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 14) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 14) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 14) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 14 := by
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

end Chunk0014

namespace Chunk0015

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 1018]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 1018], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 15⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 1016], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 15⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[15]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 15) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 15) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 15) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 15) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 15) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 15 := by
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

end Chunk0015

namespace Chunk0016

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 2041]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 2041], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 16⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 16⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 16⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[16]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 16) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 16) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 16) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 16) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 16) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 16 := by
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

end Chunk0016

namespace Chunk0017

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2056, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 17⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[17]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 17) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 17) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 17) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 17) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 17) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 17 := by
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

end Chunk0017

namespace Chunk0018

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 18⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 18⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[18]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 18) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 18) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 18) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 18) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 18) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 18 := by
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

end Chunk0018

namespace Chunk0019

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 19⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[19]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 19) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 19) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 19) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 19) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 19) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 19 := by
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

end Chunk0019

namespace Chunk0020

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 24, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 20⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[20]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 20) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 20) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 20) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 20) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 20) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 20 := by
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

end Chunk0020

namespace Chunk0021

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 56, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 21⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[21]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 21) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 21) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 21) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 21) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 21) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 21 := by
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

end Chunk0021

namespace Chunk0022

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 120, 248], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 22⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[22]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 22) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 22) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 22) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 22) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 22) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 22 := by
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

end Chunk0022

namespace Chunk0023

def targetRow : Rows := [1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 23⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[23]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 23) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 23) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 23) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 23) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 23) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexLeft modelLeaf00Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 23 := by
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

end Chunk0023

#print axioms Chunk0000.target_located
#print axioms Chunk0000.route_verified
#print axioms Chunk0001.target_located
#print axioms Chunk0001.route_verified
#print axioms Chunk0002.target_located
#print axioms Chunk0002.route_verified
#print axioms Chunk0003.target_located
#print axioms Chunk0003.route_verified
#print axioms Chunk0004.target_located
#print axioms Chunk0004.route_verified
#print axioms Chunk0005.target_located
#print axioms Chunk0005.route_verified
#print axioms Chunk0006.target_located
#print axioms Chunk0006.route_verified
#print axioms Chunk0007.target_located
#print axioms Chunk0007.route_verified
#print axioms Chunk0008.target_located
#print axioms Chunk0008.route_verified
#print axioms Chunk0009.target_located
#print axioms Chunk0009.route_verified
#print axioms Chunk0010.target_located
#print axioms Chunk0010.route_verified
#print axioms Chunk0011.target_located
#print axioms Chunk0011.route_verified
#print axioms Chunk0012.target_located
#print axioms Chunk0012.route_verified
#print axioms Chunk0013.target_located
#print axioms Chunk0013.route_verified
#print axioms Chunk0014.target_located
#print axioms Chunk0014.route_verified
#print axioms Chunk0015.target_located
#print axioms Chunk0015.route_verified
#print axioms Chunk0016.target_located
#print axioms Chunk0016.route_verified
#print axioms Chunk0017.target_located
#print axioms Chunk0017.route_verified
#print axioms Chunk0018.target_located
#print axioms Chunk0018.route_verified
#print axioms Chunk0019.target_located
#print axioms Chunk0019.route_verified
#print axioms Chunk0020.target_located
#print axioms Chunk0020.route_verified
#print axioms Chunk0021.target_located
#print axioms Chunk0021.route_verified
#print axioms Chunk0022.target_located
#print axioms Chunk0022.route_verified
#print axioms Chunk0023.target_located
#print axioms Chunk0023.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
