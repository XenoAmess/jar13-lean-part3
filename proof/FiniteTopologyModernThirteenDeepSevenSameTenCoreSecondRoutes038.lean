module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0912

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 712⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 712⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 712⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 712⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 712⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 712⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 712⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[712]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 712) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 712) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 40) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 40) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 40) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 712 := by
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

end Chunk0912

namespace Chunk0913

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 713⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 713⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 713⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 713⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 713⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[713]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 713) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 713) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 41) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 41) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 41) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 713 := by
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

end Chunk0913

namespace Chunk0914

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 714⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 714⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 714⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 714⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 714⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[714]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 714) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 714) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 42) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 42) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 42) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 714 := by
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

end Chunk0914

namespace Chunk0915

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 715⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 144], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 715⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 160], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 715⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 192], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 715⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 715⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 715⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 715⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 715⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 715⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 715⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 715⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 715⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[715]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 715) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 715) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 43) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 43) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 43) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 715 := by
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

end Chunk0915

namespace Chunk0916

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 152]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 168], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 176], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 200], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 208], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 224], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 716⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 716⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[716]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 716) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 716) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 44) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 44) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 44) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 716 := by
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

end Chunk0916

namespace Chunk0917

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 152]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 716⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[716]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 716) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 716) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 44) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 44) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 44) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 716 := by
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

end Chunk0917

namespace Chunk0918

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 184]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 717⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 216], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 717⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 232], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 717⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 240], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 717⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 472], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 488], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 496], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 717⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[717]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 717) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 717) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 45) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 45) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 45) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 717 := by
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

end Chunk0918

namespace Chunk0919

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 184]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]⟩, 717⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[717]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 717) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 717) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 45) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 45) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 45) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 717 := by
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

end Chunk0919

namespace Chunk0920

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 718⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 718⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 718⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 718⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 718⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[718]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 718) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 718) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 46) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 46) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 46) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 718 := by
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

end Chunk0920

namespace Chunk0921

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 719⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 719⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 719⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 719⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 719⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 719⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 719⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 719⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 719⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[719]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 719) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 719) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 47) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 47) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 47) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 719 := by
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

end Chunk0921

namespace Chunk0922

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 720⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 720⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 720⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 720⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 720⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[720]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 720) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 720) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 48) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 48) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 48) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 720 := by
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

end Chunk0922

namespace Chunk0923

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 721⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 721⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 721⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 721⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 721⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[721]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 721) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 721) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 49) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 49) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 49) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 721 := by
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

end Chunk0923

namespace Chunk0924

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 722⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 722⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 722⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 722⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 722⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 722⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 722⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 722⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 722⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[722]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 722) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 722) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 50) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 50) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 50) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 722 := by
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

end Chunk0924

namespace Chunk0925

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 723⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 723⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 723⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[723]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 723) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 723) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 51) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 51) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 51) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 723 := by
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

end Chunk0925

namespace Chunk0926

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 724⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 724⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 724⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 724⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 724⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 724⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 724⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[724]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 724) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 724) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 52) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 52) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 52) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 724 := by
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

end Chunk0926

namespace Chunk0927

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 725⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 725⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 725⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[725]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 725) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 725) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 53) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 53) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 53) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 725 := by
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

end Chunk0927

namespace Chunk0928

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 726⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 726⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 726⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[726]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 726) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 726) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 54) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 54) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 54) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 726 := by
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

end Chunk0928

namespace Chunk0929

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 727⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 727⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 727⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 727⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 727⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 727⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 727⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[727]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 727) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 727) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 55) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 55) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 55) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 727 := by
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

end Chunk0929

namespace Chunk0930

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 728⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 728⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 728⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 728⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 728⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 728⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[728]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 728) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 728) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 56) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 56) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 56) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 728 := by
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

end Chunk0930

namespace Chunk0931

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 729⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 729⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 729⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[729]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 729) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 729) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 57) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 57) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 57) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 729 := by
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

end Chunk0931

namespace Chunk0932

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 730⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 730⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 730⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 730⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 730⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 730⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 730⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 730⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 730⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 730⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 730⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 730⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[730]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 730) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 730) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 58) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 58) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 58) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 730 := by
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

end Chunk0932

namespace Chunk0933

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 731⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 731⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 731⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 731⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 731⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 731⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 731⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 731⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[731]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 731) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 731) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 59) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 59) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 59) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 731 := by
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

end Chunk0933

namespace Chunk0934

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 732⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 732⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 732⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 732⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 732⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 732⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 732⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[732]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 732) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 732) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 60) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 60) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 60) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 732 := by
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

end Chunk0934

namespace Chunk0935

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 733⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 733⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[733]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 733) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 733) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 61) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 61) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 61) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 733 := by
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

end Chunk0935

#print axioms Chunk0912.target_located
#print axioms Chunk0912.route_verified
#print axioms Chunk0913.target_located
#print axioms Chunk0913.route_verified
#print axioms Chunk0914.target_located
#print axioms Chunk0914.route_verified
#print axioms Chunk0915.target_located
#print axioms Chunk0915.route_verified
#print axioms Chunk0916.target_located
#print axioms Chunk0916.route_verified
#print axioms Chunk0917.target_located
#print axioms Chunk0917.route_verified
#print axioms Chunk0918.target_located
#print axioms Chunk0918.route_verified
#print axioms Chunk0919.target_located
#print axioms Chunk0919.route_verified
#print axioms Chunk0920.target_located
#print axioms Chunk0920.route_verified
#print axioms Chunk0921.target_located
#print axioms Chunk0921.route_verified
#print axioms Chunk0922.target_located
#print axioms Chunk0922.route_verified
#print axioms Chunk0923.target_located
#print axioms Chunk0923.route_verified
#print axioms Chunk0924.target_located
#print axioms Chunk0924.route_verified
#print axioms Chunk0925.target_located
#print axioms Chunk0925.route_verified
#print axioms Chunk0926.target_located
#print axioms Chunk0926.route_verified
#print axioms Chunk0927.target_located
#print axioms Chunk0927.route_verified
#print axioms Chunk0928.target_located
#print axioms Chunk0928.route_verified
#print axioms Chunk0929.target_located
#print axioms Chunk0929.route_verified
#print axioms Chunk0930.target_located
#print axioms Chunk0930.route_verified
#print axioms Chunk0931.target_located
#print axioms Chunk0931.route_verified
#print axioms Chunk0932.target_located
#print axioms Chunk0932.route_verified
#print axioms Chunk0933.target_located
#print axioms Chunk0933.route_verified
#print axioms Chunk0934.target_located
#print axioms Chunk0934.route_verified
#print axioms Chunk0935.target_located
#print axioms Chunk0935.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
