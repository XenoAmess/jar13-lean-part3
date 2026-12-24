module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0048

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 46⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 46⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[46]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 46) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 46) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 46) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 46) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 46) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 46 := by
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

end Chunk0048

namespace Chunk0049

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 47⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 47⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 47⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 47⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 47⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[47]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 47) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 47) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 47) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 47) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 47) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 47 := by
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

end Chunk0049

namespace Chunk0050

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 48⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 48⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[48]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 48) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 48) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 48) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 48) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 48) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 48 := by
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

end Chunk0050

namespace Chunk0051

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 49⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[49]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 49) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 49) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 49) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 49) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 49) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 49 := by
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

end Chunk0051

namespace Chunk0052

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 50⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 50⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 50⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[50]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 50) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 50) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 50) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 50) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 50) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 50 := by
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

end Chunk0052

namespace Chunk0053

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 51⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 51⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 51⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 51⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 51⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 51⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[51]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 51) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 51) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 51) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 51) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 51) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 51 := by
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

end Chunk0053

namespace Chunk0054

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1532], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 52⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 52⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[52]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 52) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 52) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 52) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 52) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 52) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 52 := by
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

end Chunk0054

namespace Chunk0055

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 53⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[53]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 53) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 53) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 53) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 53) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 53) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 53 := by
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

end Chunk0055

namespace Chunk0056

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 54⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 54⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 54⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 54⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 54⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[54]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 54) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 54) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 54) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 54) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 54) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 54 := by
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

end Chunk0056

namespace Chunk0057

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 55⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2560, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 55⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[55]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 55) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 55) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 55) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 55) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 55) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 55 := by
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

end Chunk0057

namespace Chunk0058

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 56⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[56]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 56) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 56) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 56) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 56) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 56) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 56 := by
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

end Chunk0058

namespace Chunk0059

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1018]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1018], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1016], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 57⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[57]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 57) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 57) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 57) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 57) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 57) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 57 := by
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

end Chunk0059

namespace Chunk0060

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 2041]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 2041], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 58⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 58⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 58⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[58]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 58) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 58) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 58) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 58) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 58) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 58 := by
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

end Chunk0060

namespace Chunk0061

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2056, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 59⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[59]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 59) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 59) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 59) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 59) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 59) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 59 := by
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

end Chunk0061

namespace Chunk0062

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 60⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 60⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[60]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 60) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 60) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 60) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 60) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 60) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 60 := by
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

end Chunk0062

namespace Chunk0063

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 61⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[61]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 61) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 61) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 61) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 61) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 61) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 61 := by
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

end Chunk0063

namespace Chunk0064

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 62⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[62]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 62) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 62) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 62) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 62) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 62) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 62 := by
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

end Chunk0064

namespace Chunk0065

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[63]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 63) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 63) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 63) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 63) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 63) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 63 := by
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

end Chunk0065

namespace Chunk0066

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 63⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[63]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 63) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 63) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 63) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 63) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexLeft modelSplit00_02Length (i := 63) (by decide)]
  unfold modelSplit00_02
  rw [modelIndexRight modelLeaf00Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 63 := by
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

end Chunk0066

namespace Chunk0067

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 64⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[64]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 64) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 64) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 64) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 64) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 64) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 64 := by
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

end Chunk0067

namespace Chunk0068

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 504], ⟨#v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]⟩, 65⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[65]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 65) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 65) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 65) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 65) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 65) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 65 := by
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

end Chunk0068

namespace Chunk0069

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 66⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[66]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 66) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 66) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 66) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 66) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 66) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 66 := by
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

end Chunk0069

namespace Chunk0070

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2560, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 2560, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 67⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[67]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 67) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 67) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 67) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 67) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 67) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 67 := by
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

end Chunk0070

namespace Chunk0071

def targetRow : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 68⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 0, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 68⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[68]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 68) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 68) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 68) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 68) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 68) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 68 := by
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

end Chunk0071

#print axioms Chunk0048.target_located
#print axioms Chunk0048.route_verified
#print axioms Chunk0049.target_located
#print axioms Chunk0049.route_verified
#print axioms Chunk0050.target_located
#print axioms Chunk0050.route_verified
#print axioms Chunk0051.target_located
#print axioms Chunk0051.route_verified
#print axioms Chunk0052.target_located
#print axioms Chunk0052.route_verified
#print axioms Chunk0053.target_located
#print axioms Chunk0053.route_verified
#print axioms Chunk0054.target_located
#print axioms Chunk0054.route_verified
#print axioms Chunk0055.target_located
#print axioms Chunk0055.route_verified
#print axioms Chunk0056.target_located
#print axioms Chunk0056.route_verified
#print axioms Chunk0057.target_located
#print axioms Chunk0057.route_verified
#print axioms Chunk0058.target_located
#print axioms Chunk0058.route_verified
#print axioms Chunk0059.target_located
#print axioms Chunk0059.route_verified
#print axioms Chunk0060.target_located
#print axioms Chunk0060.route_verified
#print axioms Chunk0061.target_located
#print axioms Chunk0061.route_verified
#print axioms Chunk0062.target_located
#print axioms Chunk0062.route_verified
#print axioms Chunk0063.target_located
#print axioms Chunk0063.route_verified
#print axioms Chunk0064.target_located
#print axioms Chunk0064.route_verified
#print axioms Chunk0065.target_located
#print axioms Chunk0065.route_verified
#print axioms Chunk0066.target_located
#print axioms Chunk0066.route_verified
#print axioms Chunk0067.target_located
#print axioms Chunk0067.route_verified
#print axioms Chunk0068.target_located
#print axioms Chunk0068.route_verified
#print axioms Chunk0069.target_located
#print axioms Chunk0069.route_verified
#print axioms Chunk0070.target_located
#print axioms Chunk0070.route_verified
#print axioms Chunk0071.target_located
#print axioms Chunk0071.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
