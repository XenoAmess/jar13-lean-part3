module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0864

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 684⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 684⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 684⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 684⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 684⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 684⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 684⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 684⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 684⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 684⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 684⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 684⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[684]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 684) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 684) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 12) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 12) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 12) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 684 := by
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

end Chunk0864

namespace Chunk0865

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 685⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 685⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 685⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 685⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 685⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 685⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 685⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 685⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[685]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 685) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 685) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 13) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 13) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 13) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 685 := by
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

end Chunk0865

namespace Chunk0866

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 685⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 685⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[685]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 685) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 685) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 13) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 13) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 13) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 685 := by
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

end Chunk0866

namespace Chunk0867

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 686⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 686⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 686⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 686⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 686⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[686]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 686) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 686) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 14) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 14) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 14) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 686 := by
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

end Chunk0867

namespace Chunk0868

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 687⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 687⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[687]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 687) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 687) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 15) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 15) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 15) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 687 := by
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

end Chunk0868

namespace Chunk0869

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 687⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 687⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[687]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 687) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 687) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 15) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 15) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 15) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 687 := by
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

end Chunk0869

namespace Chunk0870

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 687⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[687]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 687) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 687) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 15) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 15) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 15) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 687 := by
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

end Chunk0870

namespace Chunk0871

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 688⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 688⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[688]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 688) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 688) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 16) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 16) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 16) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 688 := by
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

end Chunk0871

namespace Chunk0872

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 688⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[688]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 688) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 688) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 16) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 16) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 16) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 688 := by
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

end Chunk0872

namespace Chunk0873

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 689⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 689⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 689⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 689⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 689⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[689]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 689) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 689) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 17) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 17) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 17) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 689 := by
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

end Chunk0873

namespace Chunk0874

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 690⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 690⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[690]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 690) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 690) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 18) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 18) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 18) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 690 := by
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

end Chunk0874

namespace Chunk0875

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 690⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 690⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[690]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 690) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 690) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 18) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 18) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 18) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 690 := by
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

end Chunk0875

namespace Chunk0876

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 40]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 40], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 48], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 72], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 80], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 136], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 144], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[691]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 691) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 691) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 19) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 19) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 19) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 691 := by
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

end Chunk0876

namespace Chunk0877

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 40]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 691⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 691⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[691]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 691) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 691) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 19) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 19) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 19) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 691 := by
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

end Chunk0877

namespace Chunk0878

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 692⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 692⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 692⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 692⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[692]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 692) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 692) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 20) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 20) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 20) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 692 := by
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

end Chunk0878

namespace Chunk0879

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 693⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 693⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 693⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 693⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 693⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 693⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 693⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 693⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 693⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 693⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 693⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 693⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[693]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 693) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 693) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 21) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 21) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 21) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 693 := by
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

end Chunk0879

namespace Chunk0880

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 112], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 168], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 176], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 200], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 208], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[694]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 694) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 694) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 22) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 22) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 22) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 694 := by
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

end Chunk0880

namespace Chunk0881

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 694⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 694⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[694]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 694) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 694) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 22) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 22) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 22) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 694 := by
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

end Chunk0881

namespace Chunk0882

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 695⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 695⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 695⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[695]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 695) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 695) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 23) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 23) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 23) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 695 := by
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

end Chunk0882

namespace Chunk0883

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 695⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 695⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[695]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 695) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 695) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 23) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 23) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 23) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 695 := by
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

end Chunk0883

namespace Chunk0884

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 696⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 696⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 696⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 696⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[696]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 696) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 696) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 24) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 24) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 24) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 696 := by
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

end Chunk0884

namespace Chunk0885

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 697⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 240], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 697⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 697⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 697⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 697⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 697⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[697]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 697) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 697) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 25) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 25) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 25) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 697 := by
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

end Chunk0885

namespace Chunk0886

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 697⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 697⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[697]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 697) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 697) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 25) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 25) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 25) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 697 := by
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

end Chunk0886

namespace Chunk0887

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 698⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 698⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]⟩, 698⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]⟩, 698⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[698]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 698) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 698) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 26) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 26) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 26) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 698 := by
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

end Chunk0887

#print axioms Chunk0864.target_located
#print axioms Chunk0864.route_verified
#print axioms Chunk0865.target_located
#print axioms Chunk0865.route_verified
#print axioms Chunk0866.target_located
#print axioms Chunk0866.route_verified
#print axioms Chunk0867.target_located
#print axioms Chunk0867.route_verified
#print axioms Chunk0868.target_located
#print axioms Chunk0868.route_verified
#print axioms Chunk0869.target_located
#print axioms Chunk0869.route_verified
#print axioms Chunk0870.target_located
#print axioms Chunk0870.route_verified
#print axioms Chunk0871.target_located
#print axioms Chunk0871.route_verified
#print axioms Chunk0872.target_located
#print axioms Chunk0872.route_verified
#print axioms Chunk0873.target_located
#print axioms Chunk0873.route_verified
#print axioms Chunk0874.target_located
#print axioms Chunk0874.route_verified
#print axioms Chunk0875.target_located
#print axioms Chunk0875.route_verified
#print axioms Chunk0876.target_located
#print axioms Chunk0876.route_verified
#print axioms Chunk0877.target_located
#print axioms Chunk0877.route_verified
#print axioms Chunk0878.target_located
#print axioms Chunk0878.route_verified
#print axioms Chunk0879.target_located
#print axioms Chunk0879.route_verified
#print axioms Chunk0880.target_located
#print axioms Chunk0880.route_verified
#print axioms Chunk0881.target_located
#print axioms Chunk0881.route_verified
#print axioms Chunk0882.target_located
#print axioms Chunk0882.route_verified
#print axioms Chunk0883.target_located
#print axioms Chunk0883.route_verified
#print axioms Chunk0884.target_located
#print axioms Chunk0884.route_verified
#print axioms Chunk0885.target_located
#print axioms Chunk0885.route_verified
#print axioms Chunk0886.target_located
#print axioms Chunk0886.route_verified
#print axioms Chunk0887.target_located
#print axioms Chunk0887.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
