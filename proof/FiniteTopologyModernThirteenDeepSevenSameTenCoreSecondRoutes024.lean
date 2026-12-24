module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0576

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 458⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[458]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 458) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 458) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 458) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 138) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 138) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 74) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 458 := by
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

end Chunk0576

namespace Chunk0577

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 459⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 459⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 459⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 459⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[459]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 459) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 459) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 459) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 139) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 139) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 75) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 459 := by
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

end Chunk0577

namespace Chunk0578

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 459⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[459]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 459) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 459) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 459) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 139) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 139) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 75) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 459 := by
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

end Chunk0578

namespace Chunk0579

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 460⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 460⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 460⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 460⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 460⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 460⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[460]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 460) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 460) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 460) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 140) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 140) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 76) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 460 := by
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

end Chunk0579

namespace Chunk0580

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 460⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 460⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[460]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 460) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 460) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 460) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 140) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 140) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 76) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 460 := by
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

end Chunk0580

namespace Chunk0581

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 461⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 248], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 461⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[461]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 461) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 461) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 461) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 141) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 141) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 77) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 461 := by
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

end Chunk0581

namespace Chunk0582

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 312], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 344], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 360], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 368], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 408], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 424], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 432], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 456], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 464], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 480], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 461⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[461]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 461) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 461) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 461) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 141) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 141) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 77) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 461 := by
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

end Chunk0582

namespace Chunk0583

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 461⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[461]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 461) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 461) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 461) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 141) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 141) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 77) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 461 := by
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

end Chunk0583

namespace Chunk0584

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 462⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 312], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 344], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 360], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 368], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 408], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[462]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 462) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 462) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 462) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 142) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 142) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 78) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 462 := by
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

end Chunk0584

namespace Chunk0585

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 424], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 432], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 456], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 464], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 480], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 462⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[462]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 462) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 462) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 462) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 142) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 142) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 78) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 462 := by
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

end Chunk0585

namespace Chunk0586

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 463⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[463]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 463) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 463) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 463) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 143) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 143) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 79) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 463 := by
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

end Chunk0586

namespace Chunk0587

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 463⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[463]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 463) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 463) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 463) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 143) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 143) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 79) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 463 := by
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

end Chunk0587

namespace Chunk0588

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 464⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 464⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[464]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 464) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 464) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 464) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 144) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 144) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 80) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 464 := by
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

end Chunk0588

namespace Chunk0589

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 1017, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 464⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 464⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[464]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 464) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 464) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 464) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 144) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 144) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 80) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 464 := by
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

end Chunk0589

namespace Chunk0590

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 465⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[465]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 465) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 465) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 465) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 145) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 145) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 81) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 465 := by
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

end Chunk0590

namespace Chunk0591

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 466⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 312, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 466⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 312], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 344], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 360], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 368], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 408], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 424], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 432], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 456], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 464], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 480], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 466⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[466]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 466) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 466) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 466) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 146) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 146) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 82) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 466 := by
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

end Chunk0591

namespace Chunk0592

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 3065, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]⟩, 466⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[466]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 466) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 466) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 466) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 146) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 146) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 82) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 466 := by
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

end Chunk0592

namespace Chunk0593

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 467⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 467⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 467⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 467⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 467⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[467]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 467) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 467) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 467) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 147) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 147) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 83) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 467 := by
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

end Chunk0593

namespace Chunk0594

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 467⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[467]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 467) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 467) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 467) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 147) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 147) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 83) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 467 := by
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

end Chunk0594

namespace Chunk0595

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 468⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 468⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 468⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 468⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 468⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[468]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 468) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 468) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 468) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 148) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 148) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 84) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 468 := by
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

end Chunk0595

namespace Chunk0596

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 252], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 469⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 248], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 469⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 252, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[469]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 469) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 469) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 469) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 149) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 149) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 85) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 469 := by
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

end Chunk0596

namespace Chunk0597

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 252]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 469⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 252, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 469⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[469]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 469) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 469) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 469) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 149) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 149) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 85) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 469 := by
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

end Chunk0597

namespace Chunk0598

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 470⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 470⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 470⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 470⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 470⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 470⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[470]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 470) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 470) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 470) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 150) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 150) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 86) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 470 := by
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

end Chunk0598

namespace Chunk0599

def targetRow : Rows := [1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 471⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 471⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 471⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[1016, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 256, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 471⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 471⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 256, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 471⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[471]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 471) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 471) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 471) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 151) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexRight modelSplit10_12Length (i := 151) (by decide)]
  unfold modelSplit12_15
  rw [modelIndexRight modelLeaf12Length (i := 87) (by decide)]
  unfold modelSplit13_15
  rw [modelIndexRight modelLeaf13Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 471 := by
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

end Chunk0599

#print axioms Chunk0576.target_located
#print axioms Chunk0576.route_verified
#print axioms Chunk0577.target_located
#print axioms Chunk0577.route_verified
#print axioms Chunk0578.target_located
#print axioms Chunk0578.route_verified
#print axioms Chunk0579.target_located
#print axioms Chunk0579.route_verified
#print axioms Chunk0580.target_located
#print axioms Chunk0580.route_verified
#print axioms Chunk0581.target_located
#print axioms Chunk0581.route_verified
#print axioms Chunk0582.target_located
#print axioms Chunk0582.route_verified
#print axioms Chunk0583.target_located
#print axioms Chunk0583.route_verified
#print axioms Chunk0584.target_located
#print axioms Chunk0584.route_verified
#print axioms Chunk0585.target_located
#print axioms Chunk0585.route_verified
#print axioms Chunk0586.target_located
#print axioms Chunk0586.route_verified
#print axioms Chunk0587.target_located
#print axioms Chunk0587.route_verified
#print axioms Chunk0588.target_located
#print axioms Chunk0588.route_verified
#print axioms Chunk0589.target_located
#print axioms Chunk0589.route_verified
#print axioms Chunk0590.target_located
#print axioms Chunk0590.route_verified
#print axioms Chunk0591.target_located
#print axioms Chunk0591.route_verified
#print axioms Chunk0592.target_located
#print axioms Chunk0592.route_verified
#print axioms Chunk0593.target_located
#print axioms Chunk0593.route_verified
#print axioms Chunk0594.target_located
#print axioms Chunk0594.route_verified
#print axioms Chunk0595.target_located
#print axioms Chunk0595.route_verified
#print axioms Chunk0596.target_located
#print axioms Chunk0596.route_verified
#print axioms Chunk0597.target_located
#print axioms Chunk0597.route_verified
#print axioms Chunk0598.target_located
#print axioms Chunk0598.route_verified
#print axioms Chunk0599.target_located
#print axioms Chunk0599.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
