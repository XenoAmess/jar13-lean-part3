module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0720

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 570⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 570⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 570⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 570⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 570⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 570⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 570⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 570⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 570⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 570⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 570⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 570⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 570⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 570⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 570⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[570]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 570) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 570) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 570) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 250) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 90) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 90) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 570 := by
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

end Chunk0720

namespace Chunk0721

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 571⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 571⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 571⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 571⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[571]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 571) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 571) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 571) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 251) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 91) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 91) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 571 := by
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

end Chunk0721

namespace Chunk0722

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 572⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 572⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 572⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[572]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 572) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 572) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 572) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 252) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 92) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 92) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 572 := by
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

end Chunk0722

namespace Chunk0723

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 573⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 573⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 573⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[573]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 573) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 573) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 573) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 253) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 93) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 93) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 573 := by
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

end Chunk0723

namespace Chunk0724

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1544]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 574⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[574]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 574) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 574) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 574) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 254) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 94) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 94) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 574 := by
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

end Chunk0724

namespace Chunk0725

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 575⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 575⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 575⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[575]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 575) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 575) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 575) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 255) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexLeft modelSplit15_18Length (i := 95) (by decide)]
  unfold modelSplit15_18
  rw [modelIndexRight modelLeaf15Length (i := 95) (by decide)]
  unfold modelSplit16_18
  rw [modelIndexRight modelLeaf16Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 575 := by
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

end Chunk0725

namespace Chunk0726

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 576⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 576⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 576⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 576⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 576⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 576⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 576⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 576⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 576⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 576⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 576⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 576⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[576]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 576) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 576) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 576) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 256) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 96) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 576 := by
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

end Chunk0726

namespace Chunk0727

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 577⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 577⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 577⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 577⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 577⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[577]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 577) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 577) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 577) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 257) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 97) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 577 := by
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

end Chunk0727

namespace Chunk0728

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 577⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[577]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 577) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 577) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 577) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 257) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 97) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 577 := by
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

end Chunk0728

namespace Chunk0729

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 578⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 578⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[578]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 578) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 578) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 578) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 258) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 98) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 578 := by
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

end Chunk0729

namespace Chunk0730

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 578⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 578⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[578]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 578) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 578) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 578) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 258) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 98) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 578 := by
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

end Chunk0730

namespace Chunk0731

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 579⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 579⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[579]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 579) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 579) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 579) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 259) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 99) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 579 := by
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

end Chunk0731

namespace Chunk0732

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 579⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[579]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 579) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 579) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 579) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 259) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 99) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 579 := by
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

end Chunk0732

namespace Chunk0733

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 580⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 580⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[580]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 580) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 580) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 580) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 260) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 100) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 580 := by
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

end Chunk0733

namespace Chunk0734

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 580⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[580]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 580) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 580) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 580) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 260) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 100) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 580 := by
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

end Chunk0734

namespace Chunk0735

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 581⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[581]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 581) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 581) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 581) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 261) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 101) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 581 := by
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

end Chunk0735

namespace Chunk0736

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 582⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 582⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[582]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 582) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 582) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 582) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 262) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 102) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 582 := by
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

end Chunk0736

namespace Chunk0737

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 582⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[582]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 582) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 582) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 582) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 262) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 102) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 582 := by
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

end Chunk0737

namespace Chunk0738

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 583⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 583⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 583⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 583⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[583]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 583) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 583) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 583) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 263) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 103) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 583 := by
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

end Chunk0738

namespace Chunk0739

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 583⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[583]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 583) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 583) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 583) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 263) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 103) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 583 := by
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

end Chunk0739

namespace Chunk0740

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 584⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 584⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 584⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 584⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[584]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 584) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 584) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 584) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 264) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 104) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 584 := by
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

end Chunk0740

namespace Chunk0741

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 584⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[584]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 584) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 584) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 584) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 264) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 104) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 584 := by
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

end Chunk0741

namespace Chunk0742

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 585⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 585⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[585]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 585) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 585) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 585) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 265) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 105) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 585 := by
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

end Chunk0742

namespace Chunk0743

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 585⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[585]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 585) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 585) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 585) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 265) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 105) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 585 := by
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

end Chunk0743

#print axioms Chunk0720.target_located
#print axioms Chunk0720.route_verified
#print axioms Chunk0721.target_located
#print axioms Chunk0721.route_verified
#print axioms Chunk0722.target_located
#print axioms Chunk0722.route_verified
#print axioms Chunk0723.target_located
#print axioms Chunk0723.route_verified
#print axioms Chunk0724.target_located
#print axioms Chunk0724.route_verified
#print axioms Chunk0725.target_located
#print axioms Chunk0725.route_verified
#print axioms Chunk0726.target_located
#print axioms Chunk0726.route_verified
#print axioms Chunk0727.target_located
#print axioms Chunk0727.route_verified
#print axioms Chunk0728.target_located
#print axioms Chunk0728.route_verified
#print axioms Chunk0729.target_located
#print axioms Chunk0729.route_verified
#print axioms Chunk0730.target_located
#print axioms Chunk0730.route_verified
#print axioms Chunk0731.target_located
#print axioms Chunk0731.route_verified
#print axioms Chunk0732.target_located
#print axioms Chunk0732.route_verified
#print axioms Chunk0733.target_located
#print axioms Chunk0733.route_verified
#print axioms Chunk0734.target_located
#print axioms Chunk0734.route_verified
#print axioms Chunk0735.target_located
#print axioms Chunk0735.route_verified
#print axioms Chunk0736.target_located
#print axioms Chunk0736.route_verified
#print axioms Chunk0737.target_located
#print axioms Chunk0737.route_verified
#print axioms Chunk0738.target_located
#print axioms Chunk0738.route_verified
#print axioms Chunk0739.target_located
#print axioms Chunk0739.route_verified
#print axioms Chunk0740.target_located
#print axioms Chunk0740.route_verified
#print axioms Chunk0741.target_located
#print axioms Chunk0741.route_verified
#print axioms Chunk0742.target_located
#print axioms Chunk0742.route_verified
#print axioms Chunk0743.target_located
#print axioms Chunk0743.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
