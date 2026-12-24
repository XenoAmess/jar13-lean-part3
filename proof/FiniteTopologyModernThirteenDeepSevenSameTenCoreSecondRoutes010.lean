module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0240

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[2, 0, 1, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 187⟩, #v[1, 2, 0, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[2, 0, 1, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 187⟩, #v[1, 2, 0, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[2, 0, 1, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 187⟩, #v[1, 2, 0, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[2, 0, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 187⟩, #v[1, 2, 0, 5, 6, 7, 8, 9, 3, 4, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[187]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 187) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 187) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 187) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 187) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 27) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 187 := by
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

end Chunk0240

namespace Chunk0241

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 188⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 744], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 752], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 4, 5, 6, 7, 9, 3, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 872], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[188]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 188) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 188) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 188) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 188) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 28) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 188 := by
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

end Chunk0241

namespace Chunk0242

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 880], ⟨#v[0, 1, 2, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 936], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 944], ⟨#v[0, 1, 2, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 968], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 976], ⟨#v[0, 1, 2, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 992], ⟨#v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 248], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 376], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 440], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 472], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 488], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 496], ⟨#v[0, 2, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 188⟩, #v[0, 2, 1, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 632], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 696], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 728], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 6, 7, 9, 5, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[188]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 188) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 188) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 188) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 188) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 28) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 188 := by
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

end Chunk0242

namespace Chunk0243

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 744], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 5, 6, 7, 9, 4, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 752], ⟨#v[0, 2, 1, 8, 3, 4, 5, 6, 9, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 4, 5, 6, 7, 9, 3, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 824], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 856], ⟨#v[0, 2, 1, 3, 4, 8, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 6, 8, 9, 5, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 872], ⟨#v[0, 2, 1, 3, 8, 4, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 5, 6, 8, 9, 4, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 880], ⟨#v[0, 2, 1, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 920], ⟨#v[0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 936], ⟨#v[0, 2, 1, 3, 8, 4, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 5, 7, 8, 9, 4, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 944], ⟨#v[0, 2, 1, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 968], ⟨#v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 976], ⟨#v[0, 2, 1, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 992], ⟨#v[0, 2, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 188⟩, #v[0, 2, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 188⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 188⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[188]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 188) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 188) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 188) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 188) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 28) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 188 := by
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

end Chunk0243

namespace Chunk0244

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 189⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[189]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 189) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 189) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 189) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 189) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 29) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 189 := by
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

end Chunk0244

namespace Chunk0245

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 2044]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 2044], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 190⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 2040], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 190⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 248], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 376], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 440], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 472], ⟨#v[2, 0, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 488], ⟨#v[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 496], ⟨#v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 190⟩, #v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 632], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 696], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 728], ⟨#v[2, 0, 1, 3, 4, 8, 5, 6, 9, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 6, 7, 9, 5, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 744], ⟨#v[2, 0, 1, 3, 8, 4, 5, 6, 9, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 5, 6, 7, 9, 4, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 752], ⟨#v[2, 0, 1, 8, 3, 4, 5, 6, 9, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 4, 5, 6, 7, 9, 3, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 824], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 856], ⟨#v[2, 0, 1, 3, 4, 8, 5, 9, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 6, 8, 9, 5, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 872], ⟨#v[2, 0, 1, 3, 8, 4, 5, 9, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 5, 6, 8, 9, 4, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[190]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 190) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 190) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 190) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 190) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 30) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 190 := by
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

end Chunk0245

namespace Chunk0246

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 2044]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 880], ⟨#v[2, 0, 1, 8, 3, 4, 5, 9, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 4, 5, 6, 8, 9, 3, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 920], ⟨#v[2, 0, 1, 3, 4, 8, 9, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 4, 7, 8, 9, 5, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 936], ⟨#v[2, 0, 1, 3, 8, 4, 9, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 5, 7, 8, 9, 4, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 944], ⟨#v[2, 0, 1, 8, 3, 4, 9, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 4, 5, 7, 8, 9, 3, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 968], ⟨#v[2, 0, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 3, 6, 7, 8, 9, 4, 5, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 976], ⟨#v[2, 0, 1, 8, 3, 9, 4, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 4, 6, 7, 8, 9, 3, 5, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 992], ⟨#v[2, 0, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]⟩, 190⟩, #v[1, 2, 0, 5, 6, 7, 8, 9, 3, 4, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[190]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 190) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 190) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 190) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 190) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 30) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 190 := by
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

end Chunk0246

namespace Chunk0247

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[191]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 191) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 191) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 191) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 191) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 31) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 191 := by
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

end Chunk0247

namespace Chunk0248

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[2, 0, 1, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 191⟩, #v[1, 2, 0, 3, 5, 6, 7, 8, 9, 4, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[191]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 191) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 191) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 191) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 191) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 31) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 191 := by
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

end Chunk0248

namespace Chunk0249

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 192⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 192⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 2, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 192⟩, #v[0, 2, 1, 4, 5, 6, 7, 8, 9, 3, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 192⟩, #v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[192]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 192) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 192) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 192) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 192) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 32) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 192 := by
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

end Chunk0249

namespace Chunk0250

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 193⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 1008], ⟨#v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 504], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 760], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 888], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 952], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 984], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 1000], ⟨#v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 1008], ⟨#v[0, 2, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 193⟩, #v[0, 2, 1, 4, 5, 6, 7, 8, 9, 3, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[193]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 193) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 193) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 193) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 193) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 33) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 193 := by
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

end Chunk0250

namespace Chunk0251

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 193⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 193⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[193]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 193) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 193) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 193) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 193) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 33) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 193 := by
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

end Chunk0251

namespace Chunk0252

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 194⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[194]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 194) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 194) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 194) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 194) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 34) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 194 := by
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

end Chunk0252

namespace Chunk0253

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 2044]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 2044], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 195⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 2040], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 195⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 504], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 760], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 888], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 952], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 984], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1000], ⟨#v[2, 0, 1, 3, 9, 4, 5, 6, 7, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 3, 5, 6, 7, 8, 9, 4, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1008], ⟨#v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10]⟩, 195⟩, #v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[195]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 195) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 195) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 195) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 195) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 35) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 195 := by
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

end Chunk0253

namespace Chunk0254

def targetRow : Rows := [1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 196⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[196]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 196) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 196) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 196) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 196) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 36) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 196 := by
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

end Chunk0254

namespace Chunk0255

def targetRow : Rows := [1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 197⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[197]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 197) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 197) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 197) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 197) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 37) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 197 := by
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

end Chunk0255

namespace Chunk0256

def targetRow : Rows := [1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 198⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 198⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 2, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 2, 1, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 2, 1, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 2, 1, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 198⟩, #v[0, 2, 1, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 2, 1, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 198⟩, #v[0, 2, 1, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 10, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 198⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[198]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 198) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 198) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 198) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 198) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 38) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 198 := by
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

end Chunk0256

namespace Chunk0257

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 199⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[199]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 199) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 199) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 199) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 199) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 39) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 199 := by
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

end Chunk0257

namespace Chunk0258

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[200]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 200) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 200) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 200) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 200) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 40) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 200 := by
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

end Chunk0258

namespace Chunk0259

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 24, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[201]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 201) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 201) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 201) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 201) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 41) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 201 := by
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

end Chunk0259

namespace Chunk0260

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 56, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[202]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 202) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 202) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 202) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 202) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 42) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 202 := by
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

end Chunk0260

namespace Chunk0261

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 120, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[203]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 203) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 203) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 203) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 203) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 43) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 203 := by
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

end Chunk0261

namespace Chunk0262

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[204]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 204) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 204) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 204) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 204) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 44) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 204 := by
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

end Chunk0262

namespace Chunk0263

def targetRow : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[205]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 205) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 205) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 205) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 205) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 45) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexRight modelLeaf05Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 205 := by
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

end Chunk0263

#print axioms Chunk0240.target_located
#print axioms Chunk0240.route_verified
#print axioms Chunk0241.target_located
#print axioms Chunk0241.route_verified
#print axioms Chunk0242.target_located
#print axioms Chunk0242.route_verified
#print axioms Chunk0243.target_located
#print axioms Chunk0243.route_verified
#print axioms Chunk0244.target_located
#print axioms Chunk0244.route_verified
#print axioms Chunk0245.target_located
#print axioms Chunk0245.route_verified
#print axioms Chunk0246.target_located
#print axioms Chunk0246.route_verified
#print axioms Chunk0247.target_located
#print axioms Chunk0247.route_verified
#print axioms Chunk0248.target_located
#print axioms Chunk0248.route_verified
#print axioms Chunk0249.target_located
#print axioms Chunk0249.route_verified
#print axioms Chunk0250.target_located
#print axioms Chunk0250.route_verified
#print axioms Chunk0251.target_located
#print axioms Chunk0251.route_verified
#print axioms Chunk0252.target_located
#print axioms Chunk0252.route_verified
#print axioms Chunk0253.target_located
#print axioms Chunk0253.route_verified
#print axioms Chunk0254.target_located
#print axioms Chunk0254.route_verified
#print axioms Chunk0255.target_located
#print axioms Chunk0255.route_verified
#print axioms Chunk0256.target_located
#print axioms Chunk0256.route_verified
#print axioms Chunk0257.target_located
#print axioms Chunk0257.route_verified
#print axioms Chunk0258.target_located
#print axioms Chunk0258.route_verified
#print axioms Chunk0259.target_located
#print axioms Chunk0259.route_verified
#print axioms Chunk0260.target_located
#print axioms Chunk0260.route_verified
#print axioms Chunk0261.target_located
#print axioms Chunk0261.route_verified
#print axioms Chunk0262.target_located
#print axioms Chunk0262.route_verified
#print axioms Chunk0263.target_located
#print axioms Chunk0263.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
