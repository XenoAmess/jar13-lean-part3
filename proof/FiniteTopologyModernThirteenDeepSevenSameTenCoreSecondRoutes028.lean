module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0672

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 535⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[535]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 535) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 535) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 535) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 215) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 55) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 55) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 535 := by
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

end Chunk0672

namespace Chunk0673

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 536⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[536]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 536) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 536) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 536) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 216) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 56) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 56) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 536 := by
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

end Chunk0673

namespace Chunk0674

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 536⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[536]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 536) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 536) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 536) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 216) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 56) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 56) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 536 := by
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

end Chunk0674

namespace Chunk0675

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 537⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[537]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 537) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 537) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 537) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 217) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 57) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 57) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 537 := by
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

end Chunk0675

namespace Chunk0676

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 537⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[537]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 537) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 537) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 537) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 217) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 57) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 57) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 537 := by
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

end Chunk0676

namespace Chunk0677

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 538⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[538]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 538) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 538) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 538) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 218) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 58) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 58) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 538 := by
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

end Chunk0677

namespace Chunk0678

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 538⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[538]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 538) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 538) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 538) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 218) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 58) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 58) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 538 := by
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

end Chunk0678

namespace Chunk0679

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 538⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[538]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 538) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 538) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 538) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 218) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 58) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 58) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 538 := by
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

end Chunk0679

namespace Chunk0680

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[539]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 539) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 539) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 539) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 219) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 59) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 59) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 539 := by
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

end Chunk0680

namespace Chunk0681

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 539⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[539]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 539) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 539) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 539) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 219) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 59) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 59) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 539 := by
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

end Chunk0681

namespace Chunk0682

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 539⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[539]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 539) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 539) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 539) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 219) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 59) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 59) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 539 := by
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

end Chunk0682

namespace Chunk0683

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[540]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 540) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 540) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 540) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 220) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 60) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 60) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 540 := by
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

end Chunk0683

namespace Chunk0684

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 540⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 540⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[540]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 540) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 540) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 540) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 220) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 60) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 60) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 540 := by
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

end Chunk0684

namespace Chunk0685

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[541]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 541) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 541) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 541) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 221) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 61) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 61) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 541 := by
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

end Chunk0685

namespace Chunk0686

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 542⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 56, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 542⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[542]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 542) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 542) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 542) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 222) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 62) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 62) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 542 := by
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

end Chunk0686

namespace Chunk0687

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 542⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[542]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 542) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 542) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 542) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 222) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 62) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 62) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 542 := by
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

end Chunk0687

namespace Chunk0688

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 543⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[543]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 543) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 543) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 543) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 223) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 63) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 63) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 543 := by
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

end Chunk0688

namespace Chunk0689

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 543⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[543]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 543) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 543) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 543) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 223) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 63) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 63) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexLeft modelLeaf16Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 543 := by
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

end Chunk0689

namespace Chunk0690

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 544⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 544⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 544⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 544⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 544⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 544⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 544⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 544⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 544⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 544⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[544]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 544) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 544) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 544) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 224) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 64) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 64) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 544 := by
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

end Chunk0690

namespace Chunk0691

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 545⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 545⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[545]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 545) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 545) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 545) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 225) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 65) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 65) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 545 := by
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

end Chunk0691

namespace Chunk0692

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 360], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 368], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 424], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 432], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 456], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 464], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 480], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 545⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[545]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 545) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 545) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 545) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 225) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 65) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 65) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 545 := by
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

end Chunk0692

namespace Chunk0693

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 546⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[546]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 546) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 546) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 546) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 226) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 66) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 66) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 546 := by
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

end Chunk0693

namespace Chunk0694

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 360], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 368], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 424], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 432], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 456], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 464], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 480], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 546⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[546]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 546) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 546) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 546) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 226) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 66) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 66) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 546 := by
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

end Chunk0694

namespace Chunk0695

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 547⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 547⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[547]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 547) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 547) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 547) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 227) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 67) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 67) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 547 := by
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

end Chunk0695

#print axioms Chunk0672.target_located
#print axioms Chunk0672.route_verified
#print axioms Chunk0673.target_located
#print axioms Chunk0673.route_verified
#print axioms Chunk0674.target_located
#print axioms Chunk0674.route_verified
#print axioms Chunk0675.target_located
#print axioms Chunk0675.route_verified
#print axioms Chunk0676.target_located
#print axioms Chunk0676.route_verified
#print axioms Chunk0677.target_located
#print axioms Chunk0677.route_verified
#print axioms Chunk0678.target_located
#print axioms Chunk0678.route_verified
#print axioms Chunk0679.target_located
#print axioms Chunk0679.route_verified
#print axioms Chunk0680.target_located
#print axioms Chunk0680.route_verified
#print axioms Chunk0681.target_located
#print axioms Chunk0681.route_verified
#print axioms Chunk0682.target_located
#print axioms Chunk0682.route_verified
#print axioms Chunk0683.target_located
#print axioms Chunk0683.route_verified
#print axioms Chunk0684.target_located
#print axioms Chunk0684.route_verified
#print axioms Chunk0685.target_located
#print axioms Chunk0685.route_verified
#print axioms Chunk0686.target_located
#print axioms Chunk0686.route_verified
#print axioms Chunk0687.target_located
#print axioms Chunk0687.route_verified
#print axioms Chunk0688.target_located
#print axioms Chunk0688.route_verified
#print axioms Chunk0689.target_located
#print axioms Chunk0689.route_verified
#print axioms Chunk0690.target_located
#print axioms Chunk0690.route_verified
#print axioms Chunk0691.target_located
#print axioms Chunk0691.route_verified
#print axioms Chunk0692.target_located
#print axioms Chunk0692.route_verified
#print axioms Chunk0693.target_located
#print axioms Chunk0693.route_verified
#print axioms Chunk0694.target_located
#print axioms Chunk0694.route_verified
#print axioms Chunk0695.target_located
#print axioms Chunk0695.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
