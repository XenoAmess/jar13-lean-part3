module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1392

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 432], ⟨#v[2, 0, 1, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 1021⟩, #v[1, 2, 0, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 456], ⟨#v[2, 0, 1, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 1021⟩, #v[1, 2, 0, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 464], ⟨#v[2, 0, 1, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 1021⟩, #v[1, 2, 0, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 480], ⟨#v[2, 0, 1, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 1021⟩, #v[1, 2, 0, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1021]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1021) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1021) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 349) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 29) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 29) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexLeft modelLeaf31Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1021 := by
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

end Chunk1392

namespace Chunk1393

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1022⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1022]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1022) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1022) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 350) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 30) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 30) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexLeft modelLeaf31Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1022 := by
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

end Chunk1393

namespace Chunk1394

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 936], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 944], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 968], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 976], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 992], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 792], ⟨#v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 808], ⟨#v[0, 2, 1, 3, 7, 4, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 3, 5, 8, 9, 4, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 816], ⟨#v[0, 2, 1, 7, 3, 4, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 4, 5, 8, 9, 3, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 840], ⟨#v[0, 2, 1, 3, 7, 8, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 3, 6, 8, 9, 4, 5, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 848], ⟨#v[0, 2, 1, 7, 3, 8, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 4, 6, 8, 9, 3, 5, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 864], ⟨#v[0, 2, 1, 7, 8, 3, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 5, 6, 8, 9, 3, 4, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 904], ⟨#v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 912], ⟨#v[0, 2, 1, 7, 3, 8, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 4, 7, 8, 9, 3, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 928], ⟨#v[0, 2, 1, 7, 8, 3, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 5, 7, 8, 9, 3, 4, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 960], ⟨#v[0, 2, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[0, 2, 1, 6, 7, 8, 9, 3, 4, 5, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1023]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1023) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1023) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 351) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 31) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 31) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexLeft modelLeaf31Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1023 := by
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

end Chunk1394

namespace Chunk1395

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 920], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 936], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 944], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 968], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 976], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 992], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1023⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 792], ⟨#v[2, 0, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 3, 4, 8, 9, 5, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 808], ⟨#v[2, 0, 1, 3, 7, 4, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 3, 5, 8, 9, 4, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 816], ⟨#v[2, 0, 1, 7, 3, 4, 8, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 4, 5, 8, 9, 3, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 840], ⟨#v[2, 0, 1, 3, 7, 8, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 3, 6, 8, 9, 4, 5, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 848], ⟨#v[2, 0, 1, 7, 3, 8, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 4, 6, 8, 9, 3, 5, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 864], ⟨#v[2, 0, 1, 7, 8, 3, 4, 9, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 5, 6, 8, 9, 3, 4, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 904], ⟨#v[2, 0, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 3, 7, 8, 9, 4, 5, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 912], ⟨#v[2, 0, 1, 7, 3, 8, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 4, 7, 8, 9, 3, 5, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 928], ⟨#v[2, 0, 1, 7, 8, 3, 9, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 5, 7, 8, 9, 3, 4, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 960], ⟨#v[2, 0, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]⟩, 1023⟩, #v[1, 2, 0, 6, 7, 8, 9, 3, 4, 5, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1023]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1023) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1023) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 351) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 31) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 31) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexLeft modelLeaf31Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1023 := by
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

end Chunk1395

namespace Chunk1396

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 952], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 984], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 1000], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 1008], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 568], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 600], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 4, 6, 9, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 616], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 5, 6, 9, 4, 7, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 624], ⟨#v[0, 2, 1, 7, 3, 4, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 5, 6, 9, 3, 7, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 664], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 4, 7, 9, 5, 6, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 680], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 5, 7, 9, 4, 6, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 688], ⟨#v[0, 2, 1, 7, 3, 4, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 5, 7, 9, 3, 6, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 712], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 6, 7, 9, 4, 5, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 720], ⟨#v[0, 2, 1, 7, 3, 8, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 6, 7, 9, 3, 5, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 736], ⟨#v[0, 2, 1, 7, 8, 3, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 5, 6, 7, 9, 3, 4, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 792], ⟨#v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 808], ⟨#v[0, 2, 1, 3, 7, 4, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 5, 8, 9, 4, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1024]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1024) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1024) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 352) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 32) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 32) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1024 := by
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

end Chunk1396

namespace Chunk1397

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 816], ⟨#v[0, 2, 1, 7, 3, 4, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 5, 8, 9, 3, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 840], ⟨#v[0, 2, 1, 3, 7, 8, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 6, 8, 9, 4, 5, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 848], ⟨#v[0, 2, 1, 7, 3, 8, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 6, 8, 9, 3, 5, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 864], ⟨#v[0, 2, 1, 7, 8, 3, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 5, 6, 8, 9, 3, 4, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 904], ⟨#v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 912], ⟨#v[0, 2, 1, 7, 3, 8, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 4, 7, 8, 9, 3, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 928], ⟨#v[0, 2, 1, 7, 8, 3, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 5, 7, 8, 9, 3, 4, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 960], ⟨#v[0, 2, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[0, 2, 1, 6, 7, 8, 9, 3, 4, 5, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 952], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 984], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 1000], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 1008], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1024⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 568], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 600], ⟨#v[2, 0, 1, 3, 4, 7, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 4, 6, 9, 5, 7, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 616], ⟨#v[2, 0, 1, 3, 7, 4, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 5, 6, 9, 4, 7, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 624], ⟨#v[2, 0, 1, 7, 3, 4, 5, 8, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 5, 6, 9, 3, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1024]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1024) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1024) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 352) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 32) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 32) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1024 := by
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

end Chunk1397

namespace Chunk1398

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 664], ⟨#v[2, 0, 1, 3, 4, 7, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 4, 7, 9, 5, 6, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 680], ⟨#v[2, 0, 1, 3, 7, 4, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 5, 7, 9, 4, 6, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 688], ⟨#v[2, 0, 1, 7, 3, 4, 8, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 5, 7, 9, 3, 6, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 712], ⟨#v[2, 0, 1, 3, 7, 8, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 6, 7, 9, 4, 5, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 720], ⟨#v[2, 0, 1, 7, 3, 8, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 6, 7, 9, 3, 5, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 736], ⟨#v[2, 0, 1, 7, 8, 3, 4, 5, 9, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 5, 6, 7, 9, 3, 4, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 792], ⟨#v[2, 0, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 4, 8, 9, 5, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 808], ⟨#v[2, 0, 1, 3, 7, 4, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 5, 8, 9, 4, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 816], ⟨#v[2, 0, 1, 7, 3, 4, 8, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 5, 8, 9, 3, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 840], ⟨#v[2, 0, 1, 3, 7, 8, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 6, 8, 9, 4, 5, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 848], ⟨#v[2, 0, 1, 7, 3, 8, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 6, 8, 9, 3, 5, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 864], ⟨#v[2, 0, 1, 7, 8, 3, 4, 9, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 5, 6, 8, 9, 3, 4, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 904], ⟨#v[2, 0, 1, 3, 7, 8, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 3, 7, 8, 9, 4, 5, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 912], ⟨#v[2, 0, 1, 7, 3, 8, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 4, 7, 8, 9, 3, 5, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 928], ⟨#v[2, 0, 1, 7, 8, 3, 9, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 5, 7, 8, 9, 3, 4, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 960], ⟨#v[2, 0, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]⟩, 1024⟩, #v[1, 2, 0, 6, 7, 8, 9, 3, 4, 5, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1024]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1024) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1024) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 352) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 32) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 32) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1024 := by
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

end Chunk1398

namespace Chunk1399

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1025⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1025⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1025]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1025) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1025) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 353) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 33) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 33) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1025 := by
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

end Chunk1399

namespace Chunk1400

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1026]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1026) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1026) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 354) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 34) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 34) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1026 := by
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

end Chunk1400

namespace Chunk1401

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 10, 11]⟩, 1026⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1026]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1026) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1026) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 354) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 34) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 34) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1026 := by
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

end Chunk1401

namespace Chunk1402

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1027⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1027⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 248], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 376], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 440], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 472], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 488], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 496], ⟨#v[0, 2, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[0, 2, 1, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1027⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1027⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 248], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 376], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 440], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 472], ⟨#v[2, 0, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 488], ⟨#v[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 496], ⟨#v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1027⟩, #v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1027]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1027) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1027) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 355) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 35) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 35) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1027 := by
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

end Chunk1402

namespace Chunk1403

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 856], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 872], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 880], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 920], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 936], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1028]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1028) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1028) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 356) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 36) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 36) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1028 := by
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

end Chunk1403

namespace Chunk1404

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 944], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 968], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 976], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 992], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1028⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1028]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1028) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1028) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 356) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 36) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 36) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1028 := by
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

end Chunk1404

namespace Chunk1405

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1029⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1008], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 632], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 696], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 6, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 728], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 6, 7, 9, 5, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 744], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 5, 6, 7, 9, 4, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 752], ⟨#v[0, 2, 1, 8, 3, 4, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 4, 5, 6, 7, 9, 3, 8, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 824], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 856], ⟨#v[0, 2, 1, 3, 4, 8, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 6, 8, 9, 5, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 872], ⟨#v[0, 2, 1, 3, 8, 4, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 5, 6, 8, 9, 4, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 880], ⟨#v[0, 2, 1, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 920], ⟨#v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 936], ⟨#v[0, 2, 1, 3, 8, 4, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 5, 7, 8, 9, 4, 6, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1029]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1029) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1029) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 357) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 37) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 37) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1029 := by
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

end Chunk1405

namespace Chunk1406

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 944], ⟨#v[0, 2, 1, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 968], ⟨#v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 976], ⟨#v[0, 2, 1, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 992], ⟨#v[0, 2, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[0, 2, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1029⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 952], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 984], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1000], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1008], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1029⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 632], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 696], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 728], ⟨#v[2, 0, 1, 3, 4, 8, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 6, 7, 9, 5, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 744], ⟨#v[2, 0, 1, 3, 8, 4, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 5, 6, 7, 9, 4, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 752], ⟨#v[2, 0, 1, 8, 3, 4, 5, 6, 9, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 4, 5, 6, 7, 9, 3, 8, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 824], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 856], ⟨#v[2, 0, 1, 3, 4, 8, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 6, 8, 9, 5, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1029]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1029) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1029) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 357) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 37) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 37) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1029 := by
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

end Chunk1406

namespace Chunk1407

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 872], ⟨#v[2, 0, 1, 3, 8, 4, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 5, 6, 8, 9, 4, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 880], ⟨#v[2, 0, 1, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 920], ⟨#v[2, 0, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 4, 7, 8, 9, 5, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 936], ⟨#v[2, 0, 1, 3, 8, 4, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 5, 7, 8, 9, 4, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 944], ⟨#v[2, 0, 1, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 968], ⟨#v[2, 0, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 3, 6, 7, 8, 9, 4, 5, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 976], ⟨#v[2, 0, 1, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 992], ⟨#v[2, 0, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 1029⟩, #v[1, 2, 0, 5, 6, 7, 8, 9, 3, 4, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1029]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1029) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1029) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 357) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 37) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 37) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1029 := by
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

end Chunk1407

namespace Chunk1408

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1030⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1030⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1030]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1030) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1030) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 358) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 38) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 38) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1030 := by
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

end Chunk1408

namespace Chunk1409

def targetRow : Rows := [1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 952], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 984], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1000], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1008], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 1031⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1031]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1031) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1031) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 359) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 39) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 39) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1031 := by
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

end Chunk1409

namespace Chunk1410

def targetRow : Rows := [1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1032⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1032⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1032⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1032⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1032⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1032⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1032⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1032]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1032) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1032) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 360) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 40) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 40) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1032 := by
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

end Chunk1410

namespace Chunk1411

def targetRow : Rows := [1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1033⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1033⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1033⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1033]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1033) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1033) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 361) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 41) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 41) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1033 := by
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

end Chunk1411

namespace Chunk1412

def targetRow : Rows := [1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 1034⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[2040, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1034⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10]), (⟨[2040, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1034⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10]), (⟨[4088, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 1034⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1034]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1034) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1034) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 362) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 42) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 42) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1034 := by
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

end Chunk1412

namespace Chunk1413

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1035⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1035]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1035) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1035) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 363) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 43) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 43) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1035 := by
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

end Chunk1413

namespace Chunk1414

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1036⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1036⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1036⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1036⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1036⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1036⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1036]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1036) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1036) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 364) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 44) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 44) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1036 := by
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

end Chunk1414

namespace Chunk1415

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1037⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 24, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1037⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1037]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 1037) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 1037) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexRight modelSplit21_31Length (i := 365) (by decide)]
  unfold modelSplit31_42
  rw [modelIndexLeft modelSplit31_36Length (i := 45) (by decide)]
  unfold modelSplit31_36
  rw [modelIndexLeft modelSplit31_33Length (i := 45) (by decide)]
  unfold modelSplit31_33
  rw [modelIndexRight modelLeaf31Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1037 := by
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

end Chunk1415

#print axioms Chunk1392.target_located
#print axioms Chunk1392.route_verified
#print axioms Chunk1393.target_located
#print axioms Chunk1393.route_verified
#print axioms Chunk1394.target_located
#print axioms Chunk1394.route_verified
#print axioms Chunk1395.target_located
#print axioms Chunk1395.route_verified
#print axioms Chunk1396.target_located
#print axioms Chunk1396.route_verified
#print axioms Chunk1397.target_located
#print axioms Chunk1397.route_verified
#print axioms Chunk1398.target_located
#print axioms Chunk1398.route_verified
#print axioms Chunk1399.target_located
#print axioms Chunk1399.route_verified
#print axioms Chunk1400.target_located
#print axioms Chunk1400.route_verified
#print axioms Chunk1401.target_located
#print axioms Chunk1401.route_verified
#print axioms Chunk1402.target_located
#print axioms Chunk1402.route_verified
#print axioms Chunk1403.target_located
#print axioms Chunk1403.route_verified
#print axioms Chunk1404.target_located
#print axioms Chunk1404.route_verified
#print axioms Chunk1405.target_located
#print axioms Chunk1405.route_verified
#print axioms Chunk1406.target_located
#print axioms Chunk1406.route_verified
#print axioms Chunk1407.target_located
#print axioms Chunk1407.route_verified
#print axioms Chunk1408.target_located
#print axioms Chunk1408.route_verified
#print axioms Chunk1409.target_located
#print axioms Chunk1409.route_verified
#print axioms Chunk1410.target_located
#print axioms Chunk1410.route_verified
#print axioms Chunk1411.target_located
#print axioms Chunk1411.route_verified
#print axioms Chunk1412.target_located
#print axioms Chunk1412.route_verified
#print axioms Chunk1413.target_located
#print axioms Chunk1413.route_verified
#print axioms Chunk1414.target_located
#print axioms Chunk1414.route_verified
#print axioms Chunk1415.target_located
#print axioms Chunk1415.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
